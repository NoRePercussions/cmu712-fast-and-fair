//! Single-node FAST with explicit PoWER cache-line flushes.
use vstd::prelude::*;
#[path = "durability.rs"]
pub mod durability;
#[path = "storage.rs"]
pub mod storage;
pub use storage::Record;
use storage::Storage;
use durability::{Image, Store};
#[path = "shift.rs"]
pub mod shift;

#[path = "search_over_delete.rs"]
pub mod search_over_delete;
pub use search_over_delete::insert as search_over_insert;
#[path = "spec.rs"]
pub mod spec;
pub use spec::*;

verus! {

pub struct FastNode {
    pub storage: Storage,
    pub leftmost: u64,
    pub count: usize,
    // Writer metadata retained for callers. Readers sample the storage word.
    pub epoch: u64,
    pub history: Ghost<Seq<Store>>,
}
impl FastNode {
    pub open spec fn storage_inv(&self) -> bool {
        self.storage.inv() && self.leftmost == self.storage@.ptrs[0]
    }
    pub open spec fn image(&self) -> Image { self.storage@ }
    pub open spec fn observed(&self) -> Seq<(int,int)> { durability::observe(self.image()) }
    pub open spec fn durable_model(&self) -> Seq<(int,int)> { durability::observe(self.storage.durable_view()) }
    pub open spec fn keys(&self) -> Seq<int> { self.storage@.keys }
    pub open spec fn values(&self) -> Seq<int> { self.storage@.ptrs.skip(1) }
    pub open spec fn ptrs(&self) -> Seq<int> { self.storage@.ptrs }

    pub open spec fn shaped(&self) -> bool {
        &&& self.storage_inv()
        &&& self.leftmost != 0
        &&& self.count < self.storage@.keys.len()
        &&& self.values()[self.count as int] == 0
        &&& forall |i: int| 0 <= i < self.count ==> #[trigger] self.values()[i] != 0
    }
    pub open spec fn model(&self) -> Seq<(int, int)> {
        shift::visible(self.keys().take(self.count as int), self.ptrs().take(self.count as int + 1))
    }
    pub open spec fn normalized(&self) -> bool {
        &&& self.shaped()
        &&& self.storage.clean()
        &&& self.epoch == self.storage.epoch()
        &&& null_keys(self.image())
        &&& padding_keys(self.image(),self.count as int)
        &&& forall |i: int, j: int| 0 <= i < j <= self.count ==>
            #[trigger] self.ptrs()[i] != #[trigger] self.ptrs()[j]
        &&& self.durable_model() == self.model()
    }
    pub open spec fn is_sorted(&self) -> bool { sorted(self.model()) }

    /// A normal image or one interrupted duplicate-pointer shift.
    pub open spec fn recoverable(&self) -> bool {
        self.storage_inv() && self.storage.clean() && recoverable_image(self.image())
    }

    /// Rebuild volatile metadata and remove the interrupted shift's masked slot.
    #[verifier::rlimit(80)]
    pub fn recover(&mut self)
        requires old(self).recoverable(),
        ensures durability::extends(old(self).history@,old(self).image(),self.history@,self.image()),
            durability::old_or_new(self.history@,old(self).history@.len() as int,old(self).observed(),old(self).observed()),
            durability::power_crash_safe(old(self).image(),self.history@,old(self).history@.len() as int,old(self).observed(),old(self).observed()),
            self.normalized(), self.is_sorted(), self.epoch == 0, self.storage.epoch() == 0,
            self.model() == old(self).observed(),
    {
        let ghost h0 = self.history@;
        let ghost initial = self.image();
        proof { durability::extends_refl(h0,initial); }
        let ghost original = self.observed();
        let ghost extent = choose |n: int| durability::active(self.image(), n) && (
            (forall |i: int, j: int| 0 <= i < j <= n ==>
                #[trigger] self.ptrs()[i] != #[trigger] self.ptrs()[j])
            || (exists |g: int| 0 <= g < n && self.ptrs()[g] == self.ptrs()[g+1]
                && unique_gap(self.ptrs(), g, n)));
        let mut n: usize = 0;
        while self.value_at(n) != 0
            invariant self.history@ == h0,
                durability::extends(h0,initial,self.history@,self.image()),
                self.storage_inv(), self.image() == initial,
                0 <= n <= extent < self.keys().len(),
                durability::active(self.image(), extent),
            decreases extent - n,
        { n = n + 1; }
        assert(n == extent) by {
            if n < extent { assert(self.ptrs()[n as int+1] != 0); }
        }
        self.count = n;
        self.storage.reset_epoch();
        self.epoch = 0;
        proof { self.image_at_count(); }
        let mut g: usize = 0;
        while g < n && self.ptr_at(g) != self.ptr_at(g+1)
            invariant self.history@ == h0,
                durability::extends(h0,initial,self.history@,self.image()),
                self.storage_inv(), self.image() == initial,
                self.count == n, n == extent, self.epoch == 0, self.storage.epoch() == 0,
                g <= n, durability::active(self.image(), n as int),
                forall |j: int| 0 <= j < g ==> #[trigger] self.ptrs()[j] != self.ptrs()[j+1],
            decreases n - g,
        { g = g + 1; }
        if g < n {
            assert(unique_gap(self.ptrs(), g as int, n as int)) by {
                let gap = choose |gap: int| 0 <= gap < n && self.ptrs()[gap] == self.ptrs()[gap+1]
                    && unique_gap(self.ptrs(), gap, n as int);
                assert(gap == g);
            }
            let ghost bh = self.history@;
            let ghost bs = self.image();
            self.shift_left_gap(n, g);
            proof {
                durability::safe_block(h0,initial,bh,bs,self.history@,self.image(),original,original,original);
                durability::active_view(self.image(),n as int);
            }
            proof { drop_masked_last(self.keys().take(n as int), self.ptrs().take(n as int+1)); }
            assert(self.keys().take(n as int).take(n as int-1) =~= self.keys().take(n as int-1));
            assert(self.ptrs().take(n as int+1).take(n as int) =~= self.ptrs().take(n as int));
            let ghost short_keys = self.keys().take(n as int-1);
            let ghost short_ptrs = self.ptrs().take(n as int);
            let ghost bh = self.history@;
            let ghost bs = self.image();
            self.write_unused_key(n-1, n);
            proof { durability::safe_step(h0,initial,bh,bs,self.history@.last(),original,original); }
            let ghost before_seal = self.ptrs();
            let ghost bh = self.history@;
            let ghost bs = self.image();
            self.write_value(n-1, 0);
            self.count = n-1;
            assert(self.keys().take(n as int-1) =~= short_keys);
            assert(self.ptrs().take(n as int) =~= short_ptrs);
            assert forall |i: int| 0 <= i < self.count implies #[trigger] self.values()[i] != 0 by {
                assert(self.values()[i] == before_seal[i+1]);
            }
            assert forall |i: int, j: int| 0 <= i < j <= self.count implies
                #[trigger] self.ptrs()[i] != #[trigger] self.ptrs()[j] by {
                assert(self.ptrs()[i] == before_seal[i] && self.ptrs()[j] == before_seal[j]);
            }
            proof {
                self.image_at_count();
                durability::shape_normal(self.image(),self.count as int);
                durability::safe_step(h0,initial,bh,bs,self.history@.last(),original,original);
            }
        } else {
            assert forall |i: int, j: int| 0 <= i < j <= n implies
                #[trigger] self.ptrs()[i] != #[trigger] self.ptrs()[j] by {
                if self.ptrs()[i] == self.ptrs()[j] {
                    let gap = choose |gap: int| 0 <= gap < n && self.ptrs()[gap] == self.ptrs()[gap+1]
                        && unique_gap(self.ptrs(), gap, n as int);
                    assert(i == gap && j == gap+1);
                }
            }
        }
        let slots = self.storage.len();
        let count = self.count;
        let mut i = count;
        while i < slots
            invariant self.storage_inv(), self.leftmost != 0, self.epoch == 0, self.storage.epoch() == 0,
                self.count == count,
                self.shaped(), durability::active(self.image(),count as int),
                self.count <= i <= slots, slots == self.keys().len(),
                self.observed() == original,
                durability::physical_shape(self.image()),
                forall |a: int, b: int| 0 <= a < b <= self.count ==>
                    #[trigger] self.ptrs()[a] != #[trigger] self.ptrs()[b],
                forall |j: int| count <= j < i ==> #[trigger] self.keys()[j] == u64::MAX,
                durability::extends(h0,initial,self.history@,self.image()),
                durability::old_or_new(self.history@,h0.len() as int,original,original),
            decreases slots-i,
        {
            if self.key_at(i) != u64::MAX {
                let ghost bh = self.history@;
                let ghost bs = self.image();
                self.write_unused_key(i, count);
                proof { durability::safe_step(h0,initial,bh,bs,self.history@.last(),original,original); }
            }
            i = i + 1;
        }
        proof {
            assert forall |j: int| 0 <= j < slots && #[trigger] self.ptrs()[j+1] == 0
                implies self.keys()[j] == u64::MAX by {
                assert(j >= count);
            }
            self.image_at_count();
            durability::prove_power_crash_safe(initial, self.history@, h0.len() as int, original, original);
        }
        self.storage.flush_pending();
        proof { self.image_at_count(); }
    }

    pub proof fn image_at_count(&self)
        requires self.shaped(),
        ensures durability::active(self.image(), self.count as int),
            self.observed() == self.model(), self.storage.clean() ==> self.durable_model() == self.model(),
    {
        assert(self.ptrs()[self.count as int + 1] == self.values()[self.count as int]);
        assert forall |i: int| 0 <= i <= self.count implies #[trigger] self.ptrs()[i] != 0 by {
            if i > 0 {
                assert(self.ptrs()[i] == self.values()[i-1]);
                assert(self.values()[i-1] != 0);
            }
        }
        durability::active_view(self.image(), self.count as int);
    }

    pub proof fn model_elements(&self)
        requires self.normalized(),
        ensures self.model().len() == self.count,
            forall |i: int| 0 <= i < self.count ==>
                #[trigger] self.model()[i] == (self.keys()[i], self.values()[i]),
    {
        let k = self.keys().take(self.count as int);
        let p = self.ptrs().take(self.count as int + 1);
        assert forall |i: int| 0 <= i < self.count implies #[trigger] p[i] != p[i + 1] by {
            assert(p[i] == self.ptrs()[i] && p[i + 1] == self.ptrs()[i + 1]);
        }
        unmasked_length(k, p);
        assert forall |i: int| 0 <= i < self.count implies
            #[trigger] self.model()[i] == (self.keys()[i], self.values()[i]) by {
            assert(p[i + 1] == self.values()[i]);
        }
    }

    pub fn insert(&mut self, key: u64, value: u64) -> (done: bool)
        requires old(self).normalized(), old(self).is_sorted(),
        ensures history_motion(self.history@,old(self).history@.len() as int,true,key as int),
            durability::extends(old(self).history@,old(self).image(),self.history@,self.image()),
            durability::old_or_new(self.history@,old(self).history@.len() as int,old(self).model(),self.model()),
            durability::power_crash_safe(old(self).image(),self.history@,old(self).history@.len() as int,old(self).model(),self.model()),
            self.normalized(), self.is_sorted(),
            done ==> self.model().len() == old(self).model().len() + 1
                && self.model().contains((key as int, value as int)),
            done ==> exists |p: int| 0 <= p <= old(self).model().len()
                && self.model() == old(self).model().take(p)
                    + seq![(key as int, value as int)] + old(self).model().skip(p),
            !done ==> self.model() == old(self).model() && self.count == old(self).count
                && self.epoch == old(self).epoch && self.image() == old(self).image()
                && self.history@ == old(self).history@,
            self.keys().len() == old(self).keys().len(),
            self.leftmost == old(self).leftmost,
            operation_epoch(old(self).storage.epoch(),self.storage.epoch(),true,done),
            done ==> self.storage.epoch() % 2 == 0,
    {
        proof { empty_motion(self.history@,true,key as int); }
        proof { durability::extends_refl(self.history@,self.image()); }
        proof {
            self.image_at_count();
            durability::shape_normal(self.image(), self.count as int);
            assert(recoverable_image(self.image()));
            durability::prove_power_crash_safe(
                self.image(), self.history@, self.history@.len() as int, self.model(), self.model());
        }
        proof { self.model_elements(); }
        let slots = self.storage.len();
        if value == 0 || value == self.leftmost || self.storage.read_epoch() == u64::MAX
            || self.count >= slots - 1 { return false; }
        let mut i = 0;
        while i < self.count
            invariant i <= self.count,
                self.history@ == old(self).history@,
                durability::power_crash_safe(old(self).image(),self.history@,
                    old(self).history@.len() as int,old(self).model(),old(self).model()),
                history_motion(self.history@,old(self).history@.len() as int,true,key as int),
                self.image() == old(self).image(),
                durability::extends(old(self).history@,old(self).image(),self.history@,self.image()),
                self.normalized(), self.is_sorted(),
                self.count == old(self).count, self.epoch == old(self).epoch, self.storage.epoch() == old(self).storage.epoch(),
                self.keys().len() == old(self).keys().len(),
                self.model() == old(self).model(), self.keys() == old(self).keys(),
                self.values() == old(self).values(), self.leftmost == old(self).leftmost,
                self.storage.id() == old(self).storage.id(),
                forall |j: int| 0 <= j < i ==> #[trigger] self.values()[j] != value,
            decreases self.count - i,
        {
            if self.value_at(i) == value { return false; }
            i = i + 1;
        }
        let mut pos = 0;
        while pos < self.count && self.key_at(pos) < key
            invariant pos <= self.count,
                self.history@ == old(self).history@,
                durability::power_crash_safe(old(self).image(),self.history@,
                    old(self).history@.len() as int,old(self).model(),old(self).model()),
                history_motion(self.history@,old(self).history@.len() as int,true,key as int),
                self.image() == old(self).image(),
                durability::extends(old(self).history@,old(self).image(),self.history@,self.image()),
                self.normalized(), self.is_sorted(),
                self.count == old(self).count, self.epoch == old(self).epoch, self.storage.epoch() == old(self).storage.epoch(),
                self.keys().len() == old(self).keys().len(),
                self.model() == old(self).model(), self.keys() == old(self).keys(),
                self.values() == old(self).values(), self.leftmost == old(self).leftmost,
                self.storage.id() == old(self).storage.id(),
                forall |j: int| 0 <= j < pos ==> #[trigger] self.keys()[j] < key,
            decreases self.count - pos,
        {
            pos = pos + 1;
        }
        if pos < self.count && self.key_at(pos) == key { return false; }
        proof { self.model_elements(); }
        let ghost old_model = self.model();
        proof {
            assert forall |j: int| 0 <= j <= self.count implies #[trigger] self.ptrs()[j] != value by {
                if j == 0 { assert(self.ptrs()[j] == self.leftmost); }
                else { assert(self.ptrs()[j] == self.values()[j - 1]); }
            }
            if pos > 0 { assert(old_model[pos as int - 1].0 < key); }
            if pos < self.count { assert(key < old_model[pos as int].0); }
            sorted_insert(old_model, pos as int, key as int, value as int);
        }
        self.insert_at(pos, key, value);
        proof {
            durability::prove_power_crash_safe(
                old(self).image(), self.history@, old(self).history@.len() as int, old_model, self.model());
        }
        assert(self.model()[pos as int] == (key as int, value as int));
        assert(self.model().contains(self.model()[pos as int]));
        assert(exists |p: int| 0 <= p <= old_model.len()
            && self.model() == old_model.take(p) + seq![(key as int, value as int)] + old_model.skip(p)) by {
            assert(self.model() == old_model.take(pos as int)
                + seq![(key as int, value as int)] + old_model.skip(pos as int));
        }
        true
    }

    pub fn delete(&mut self, key: u64) -> (done: bool)
        requires old(self).normalized(), old(self).is_sorted(),
        ensures history_motion(self.history@,old(self).history@.len() as int,false,-1),
            durability::extends(old(self).history@,old(self).image(),self.history@,self.image()),
            durability::old_or_new(self.history@,old(self).history@.len() as int,old(self).model(),self.model()),
            durability::power_crash_safe(old(self).image(),self.history@,old(self).history@.len() as int,old(self).model(),self.model()),
            self.normalized(), self.is_sorted(),
            done ==> self.model().len() + 1 == old(self).model().len(),
            done ==> exists |p: int| 0 <= p < old(self).model().len()
                && old(self).model()[p].0 == key
                && self.model() == old(self).model().take(p) + old(self).model().skip(p + 1),
            !done ==> self.model() == old(self).model() && self.count == old(self).count
                && self.epoch == old(self).epoch && self.image() == old(self).image()
                && self.history@ == old(self).history@,
            self.keys().len() == old(self).keys().len(),
            self.leftmost == old(self).leftmost,
            operation_epoch(old(self).storage.epoch(),self.storage.epoch(),false,done),
            done ==> self.storage.epoch() % 2 == 1,
    {
        proof { empty_motion(self.history@,false,-1); }
        proof { durability::extends_refl(self.history@,self.image()); }
        proof {
            self.image_at_count();
            durability::shape_normal(self.image(), self.count as int);
            assert(recoverable_image(self.image()));
            durability::prove_power_crash_safe(
                self.image(), self.history@, self.history@.len() as int, self.model(), self.model());
        }
        proof { self.model_elements(); }
        if self.storage.read_epoch() == u64::MAX { return false; }
        let mut i = 0;
        while i < self.count
            invariant i <= self.count,
                self.history@ == old(self).history@,
                durability::power_crash_safe(old(self).image(),self.history@,
                    old(self).history@.len() as int,old(self).model(),old(self).model()),
                history_motion(self.history@,old(self).history@.len() as int,false,-1),
                self.image() == old(self).image(),
                durability::extends(old(self).history@,old(self).image(),self.history@,self.image()),
                self.normalized(), self.is_sorted(), self.epoch < u64::MAX,
                self.count == old(self).count, self.epoch == old(self).epoch, self.storage.epoch() == old(self).storage.epoch(),
                self.keys().len() == old(self).keys().len(),
                self.model() == old(self).model(), self.keys() == old(self).keys(),
                self.values() == old(self).values(), self.leftmost == old(self).leftmost,
                self.storage.id() == old(self).storage.id(),
            decreases self.count - i,
        {
            if self.key_at(i) == key {
                proof { self.model_elements(); }
                let ghost before = self.model();
                proof { sorted_delete(before, i as int); }
                self.delete_at(i);
                proof {
                    durability::prove_power_crash_safe(
                        old(self).image(), self.history@, old(self).history@.len() as int, before, self.model());
                }
                assert(exists |p: int| 0 <= p < before.len() && before[p].0 == key
                    && self.model() == before.take(p) + before.skip(p + 1)) by {
                    assert(before[i as int].0 == key);
                    assert(self.model() == before.take(i as int) + before.skip(i as int + 1));
                }
                return true;
            }
            i = i + 1;
        }
        false
    }

    /// Search the persisted record image, including a partially shifted node.
    /// This contract concerns an exclusive, stable image, not concurrent loads.
    pub fn search(&self, key: u64) -> (out: u64)
        requires self.storage_inv(),
        ensures out == lookup(self.observed(), key as int),
    {
        let slots = self.storage.len();
        let mut i: usize = 0;
        let mut prev = self.leftmost;
        assert(self.keys().skip(0) =~= self.keys());
        assert(self.ptrs().skip(0) =~= self.ptrs());
        while i < slots
            invariant self.storage_inv(), i <= slots,
                slots == self.keys().len(), prev == self.ptrs()[i as int],
                lookup(self.observed(), key as int)
                    == lookup(durability::view(self.keys().skip(i as int),
                        self.ptrs().skip(i as int)), key as int),
            decreases slots - i,
        {
            let value = self.value_at(i);
            let ghost ks = self.keys().skip(i as int);
            let ghost ps = self.ptrs().skip(i as int);
            assert(ks.len() > 0 && ps.len() == ks.len() + 1);
            assert(ps[0] == prev && ps[1] == value);
            assert(ks[0] == self.keys()[i as int]);
            proof { reveal(durability::view); reveal(lookup); }
            if value == 0 { return 0; }
            if value != prev {
                let found = self.key_at(i);
                if found == key { return value; }
            }
            proof {
                let tail = durability::view(ks.drop_first(), ps.drop_first());
                if value != prev {
                    assert(durability::view(ks, ps) == seq![(ks[0], ps[1])] + tail);
                    assert((seq![(ks[0], ps[1])] + tail).drop_first() =~= tail);
                    assert((seq![(ks[0], ps[1])] + tail)[0] == (ks[0], ps[1]));
                    reveal(lookup);
                }
                assert(lookup(durability::view(ks, ps), key as int) == lookup(tail, key as int));
                assert(self.keys().skip(i as int).drop_first()
                    =~= self.keys().skip(i as int + 1));
                assert(self.ptrs().skip(i as int).drop_first()
                    =~= self.ptrs().skip(i as int + 1));
            }
            prev = value;
            i = i + 1;
        }
        proof { reveal(durability::view); reveal(lookup); }
        0
    }

    pub fn get_forward(&self, key: u64) -> (out: u64)
        requires self.normalized(), self.is_sorted(),
        ensures out == lookup(self.model(), key as int),
    {
        proof { self.model_elements(); }
        let mut i = 0;
        while i <= self.count
            invariant i <= self.count, self.normalized(), self.is_sorted(),
                self.model().len() == self.count,
                forall |j: int| 0 <= j < self.count ==>
                    #[trigger] self.model()[j] == (self.keys()[j], self.values()[j]),
                forall |j: int| 0 <= j < i ==> #[trigger] self.keys()[j] != key,
            decreases self.count - i,
        {
            let value = self.value_at(i);
            if value == 0 {
                assert(i == self.count);
                proof {
                    assert forall |j: int| 0 <= j < self.model().len()
                        implies #[trigger] self.model()[j].0 != key by {
                        assert(self.model()[j].0 == self.keys()[j]);
                    }
                    lookup_missing(self.model(), key as int);
                }
                return 0;
            }
            assert(i < self.count);
            let k = self.key_at(i);
            if k == key {
                let candidate = self.value_at(i);
                let prev = self.ptr_at(i);
                assert(self.ptrs()[i as int] != self.ptrs()[i as int + 1]);
                assert(self.ptrs()[i as int + 1] == self.values()[i as int]);
                assert(candidate != prev);
                let again = self.key_at(i);
                assert(again == k);
                if candidate != prev && again == k {
                    proof { lookup_unique(self.model(), i as int); }
                    return candidate;
                }
                assert(false);
            }
            i = i + 1;
        }
        0
    }

    pub fn get_backward(&self, key: u64) -> (out: u64)
        requires self.normalized(), self.is_sorted(),
        ensures out == lookup(self.model(), key as int),
    {
        proof { self.model_elements(); }
        let mut i = self.count;
        while i > 0
            invariant i <= self.count, self.normalized(), self.is_sorted(),
                self.model().len() == self.count,
                forall |j: int| 0 <= j < self.count ==>
                    #[trigger] self.model()[j] == (self.keys()[j], self.values()[j]),
                forall |j: int| i <= j < self.count ==> #[trigger] self.keys()[j] != key,
            decreases i,
        {
            i = i - 1;
            let k = self.key_at(i);
            if k == key {
                let prev = self.ptr_at(i);
                let candidate = self.value_at(i);
                assert(self.ptrs()[i as int] != self.ptrs()[i as int + 1]);
                assert(self.ptrs()[i as int + 1] == self.values()[i as int]);
                assert(candidate != prev);
                let again = self.key_at(i);
                assert(again == k);
                if candidate != 0 && candidate != prev && again == k {
                    proof { lookup_unique(self.model(), i as int); }
                    return candidate;
                }
                assert(false);
            }
        }
        proof {
            assert forall |j: int| 0 <= j < self.model().len()
                implies #[trigger] self.model()[j].0 != key by {
                assert(self.model()[j].0 == self.keys()[j]);
            }
            lookup_missing(self.model(), key as int);
        }
        0
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn get(&self, key: u64) -> (out: u64)
        requires self.normalized(), self.is_sorted(),
        ensures out == lookup(self.model(), key as int),
    {
        loop
            invariant self.normalized(), self.is_sorted(),
        {
            let epoch = self.storage.read_epoch();
            let result = if epoch % 2 == 0 { self.get_forward(key) } else { self.get_backward(key) };
            if self.storage.read_epoch() == epoch { return result; }
            assert(false); // Under exclusive access both reads observe the same epoch.
        }
    }
    pub open spec fn content(&self, limit: int) -> Seq<(int, int)> {
        shift::visible(self.keys().take(limit), self.ptrs().take(limit + 1))
    }

    fn ptr_at(&self, i: usize) -> (out: u64)
        requires self.storage_inv(), i <= self.keys().len(),
        ensures out == self.ptrs()[i as int],
    {
        if i == 0 { self.leftmost } else { self.value_at(i - 1) }
    }

    #[verifier::rlimit(25)]
    fn shift_right_gap(&mut self, limit: usize, pos: usize, Ghost(introduced): Ghost<int>)
        requires old(self).storage_inv(), 1 <= limit < old(self).storage@.keys.len(), pos < limit,
            old(self).values()[limit as int] == 0,
            old(self).ptrs()[limit as int - 1] == old(self).ptrs()[limit as int],
            forall |i: int| 0 <= i <= limit ==> #[trigger] old(self).ptrs()[i] != 0,
            unique_gap(old(self).ptrs(), limit as int - 1, limit as int),
            ordered_prefix(old(self).image(),active_width(old(self).image(),limit as int)),
        ensures null_keys(old(self).image()) ==> null_keys(self.image()),
            self.keys().skip(limit as int) == old(self).keys().skip(limit as int),
            ordered_prefix(self.image(),active_width(self.image(),limit as int)),
            history_motion(self.history@,old(self).history@.len() as int,true,introduced),
            durability::active(self.image(),limit as int),
            durability::preserves(self.history@,old(self).history@.len() as int,old(self).content(limit as int)),
            durability::extends(old(self).history@,old(self).image(),self.history@,self.image()),
            durability::preserves_bounded(self.history@,old(self).history@.len() as int,
                limit as int,old(self).content(limit as int)),
            self.storage_inv(), self.storage.id() == old(self).storage.id(),
            self.keys().len() == old(self).keys().len(),
            self.content(limit as int) == old(self).content(limit as int),
            self.ptrs()[pos as int] == self.ptrs()[pos as int + 1],
            pos + 1 < limit ==> self.keys()[pos as int] == self.keys()[pos as int + 1],
            forall |i: int| 0 <= i <= limit ==> #[trigger] self.ptrs()[i] != 0,
            unique_gap(self.ptrs(), pos as int, limit as int),
            forall |i: int| 0 <= i <= limit ==>
                old(self).ptrs().take(limit as int + 1).contains(#[trigger] self.ptrs()[i]),
            self.values().skip(limit as int) == old(self).values().skip(limit as int),
            self.count == old(self).count, self.epoch == old(self).epoch, self.storage.epoch() == old(self).storage.epoch(),
                self.keys().len() == old(self).keys().len(),
            self.leftmost == old(self).leftmost,
    {
        assert(durability::active(self.image(),limit as int));
        proof { empty_motion(self.history@,true,introduced); }
        proof { durability::shape_gap(self.image(),limit as int,limit as int-1); }
        let ghost h0 = self.history@;
        let ghost s0 = self.image();
        proof { durability::extends_refl(h0,s0); }
        let ghost original = self.content(limit as int);
        let ghost records = self.storage.id();
        let ghost tail = self.values().skip(limit as int);
        let ghost original_ptrs = self.ptrs().take(limit as int + 1);
        assert forall |i: int| 0 <= i <= limit implies original_ptrs.contains(#[trigger] self.ptrs()[i]) by {
            assert(original_ptrs[i] == self.ptrs()[i]);
            assert(original_ptrs.contains(original_ptrs[i]));
        }
        let mut gap = limit - 1;
        while gap > pos
            invariant null_keys(old(self).image()) ==> null_keys(self.image()),
                self.keys().skip(limit as int) == old(self).keys().skip(limit as int),
                ordered_prefix(self.image(),active_width(self.image(),limit as int)),
                history_motion(self.history@,h0.len() as int,true,introduced),
                durability::physical_shape(self.image()),
                durability::active(self.image(),limit as int),
                durability::extends(h0,s0,self.history@,self.image()),
                durability::preserves_bounded(self.history@,h0.len() as int,limit as int,original),
                self.storage_inv(), self.storage.id() == records,
                self.keys().len() == old(self).keys().len(),
                pos <= gap < limit <= self.storage@.keys.len(),
                gap + 1 < limit ==> self.keys()[gap as int] == self.keys()[gap as int + 1],
                self.content(limit as int) == original,
                self.ptrs()[gap as int] == self.ptrs()[gap as int + 1],
                forall |i: int| 0 <= i <= limit ==> #[trigger] self.ptrs()[i] != 0,
                self.values().skip(limit as int) == tail,
                unique_gap(self.ptrs(), gap as int, limit as int),
                forall |i: int| 0 <= i <= limit ==> original_ptrs.contains(#[trigger] self.ptrs()[i]),
                self.count == old(self).count, self.epoch == old(self).epoch, self.storage.epoch() == old(self).storage.epoch(),
                self.keys().len() == old(self).keys().len(),
                self.leftmost == old(self).leftmost,
            decreases gap,
        {
            let ghost k = self.keys().take(limit as int);
            let ghost p = self.ptrs().take(limit as int + 1);
            let key = self.key_at(gap - 1);
            proof { shift::masked_at(k, p, gap as int, key as int); }
            let ghost full_keys = self.keys();
            let ghost bh = self.history@;
            let ghost bs = self.image();
            self.write_key(gap, key);
            assert(self.keys().skip(limit as int) =~= bs.keys.skip(limit as int));
            proof { take_update(full_keys, limit as int, gap as int, key as int); }
            assert(self.content(limit as int) == original);
            assert(durability::active(self.image(),limit as int));
            proof { durability::shape_gap(self.image(),limit as int,gap as int); }
            proof {
                gap_width(bs,limit as int,gap as int);
                gap_width(self.image(),limit as int,gap as int);
                let w = active_width(bs,limit as int);
                if gap < w { assert(bs.keys[gap as int-1] <= bs.keys[gap as int]); }
                ordered_update(bs,gap as int,key as int,w);
            }
            proof {
                key_store_sources(bs, self.image(), limit as int, introduced, gap as int, gap as int-1);
            }
            proof {
                record_motion(bh, h0.len() as int, self.history@.last(), bs, self.image(), true, introduced, limit as int, limit as int, -1);
            }
            proof { durability::append_bounded(h0,s0,bh,bs,self.history@.last(),limit as int,original); }

            let prev = self.ptr_at(gap - 1);
            let ghost k2 = self.keys().take(limit as int);
            let ghost full_ptrs = self.ptrs();
            let ghost full_values = self.values();
            proof { shift::move_gap(k2, p, gap as int - 1); }
            proof { move_unique_gap(full_ptrs, gap as int, limit as int); }
            let ghost bh = self.history@;
            let ghost bs = self.image();
            self.write_ptr(gap, prev);
            proof { take_update(full_ptrs, limit as int + 1, gap as int, prev as int); }
            assert(self.values().skip(limit as int) =~= full_values.skip(limit as int));
            assert forall |i: int| 0 <= i <= limit implies #[trigger] self.ptrs()[i] != 0 by {
                if i != gap { assert(self.ptrs()[i] == full_ptrs[i]); }
            }
            assert forall |i: int| 0 <= i <= limit implies original_ptrs.contains(#[trigger] self.ptrs()[i]) by {
                if i != gap { assert(self.ptrs()[i] == full_ptrs[i]); }
                else { assert(self.ptrs()[i] == full_ptrs[gap as int - 1]); }
            }
            assert(self.content(limit as int) == original);
            assert(durability::active(self.image(),limit as int));
            proof { durability::shape_gap(self.image(),limit as int,gap as int-1); }
            proof {
                gap_width(bs,limit as int,gap as int);
                gap_width(self.image(),limit as int,gap as int-1);
                if gap + 1 == limit {
                    assert(bs.keys[gap as int-1] == bs.keys[gap as int]);
                    ordered_extend(bs,gap as int);
                }
                ordered_copy(bs,self.image(),limit as int,limit as int);
            }
            proof {
                pointer_store_sources(bs, self.image(), limit as int, limit as int, introduced, limit as int-2);
            }
            proof {
                record_motion(bh, h0.len() as int, self.history@.last(), bs, self.image(), true, introduced, limit as int, limit as int, gap as int-1);
            }
            proof { durability::append_bounded(h0,s0,bh,bs,self.history@.last(),limit as int,original); }
            gap = gap - 1;
        }
        proof { durability::bounded_preserves(self.history@,h0.len() as int,limit as int,original); }
    }

    #[verifier::rlimit(70)]
    fn insert_at(&mut self, pos: usize, key: u64, value: u64)
        requires old(self).normalized(), old(self).is_sorted(),
            sorted(old(self).model().take(pos as int)
                + seq![(key as int,value as int)] + old(self).model().skip(pos as int)), pos <= old(self).count,
            old(self).count + 1 < old(self).storage@.keys.len(), old(self).epoch < u64::MAX,
            value != 0,
            forall |i: int| 0 <= i <= old(self).count ==> #[trigger] old(self).ptrs()[i] != value,
        ensures history_motion(self.history@,old(self).history@.len() as int,true,key as int),
            durability::extends(old(self).history@,old(self).image(),self.history@,self.image()),
            durability::old_or_new(self.history@,old(self).history@.len() as int,old(self).model(),self.model()),
            self.keys().len() == old(self).keys().len(),
            self.normalized(), self.storage.id() == old(self).storage.id(),
            self.count == old(self).count + 1,
            self.epoch == if old(self).epoch % 2 == 1 { old(self).epoch + 1 } else { old(self).epoch as int },
            self.epoch % 2 == 0,
            self.leftmost == old(self).leftmost,
            self.model() == old(self).model().take(pos as int)
                + seq![(key as int, value as int)] + old(self).model().skip(pos as int),
    {
        proof { empty_motion(self.history@,true,key as int); }
        proof {
            reveal(FastNode::normalized);
            reveal(FastNode::shaped);
        }
        let slots = self.storage.len();
        assert(self.count + 1 < slots);
        let n = self.count;
        let limit = n + 1;
        let ghost h0 = self.history@;
        let ghost s0 = self.image();
        let ghost original = self.model();
        let ghost target = original.take(pos as int) + seq![(key as int,value as int)] + original.skip(pos as int);
        proof { self.image_at_count(); durability::shape_normal(self.image(),self.count as int); durability::extends_refl(h0,s0); }
        proof { self.model_elements(); normalized_order(self.image(),original,n as int); }
        let ghost old_keys = self.keys().take(n as int);
        let ghost old_ptrs = self.ptrs().take(n as int + 1);
        let ghost original_values = self.values();
        assert forall |j: int| 0 <= j < n implies #[trigger] original_values[j] != 0 by { }
        let epoch = self.storage.read_epoch();
        self.epoch = if epoch % 2 == 1 { self.storage.advance_epoch() } else { epoch };
        assert(self.storage.epoch() % 2 == 0);
        // Figure 1 step (2): place the new NULL sentinel first.
        let ghost bh = self.history@;
        let ghost bs = self.image();
        self.write_value(limit, 0);
        assert(self.keys().take(n as int) =~= old_keys);
        assert(self.ptrs().take(n as int + 1) =~= old_ptrs);
        assert(self.content(n as int) == original);
        proof { self.image_at_count(); durability::shape_normal(self.image(),self.count as int); }
        proof {
            assert(active_width(bs,n as int) == n && active_width(self.image(),n as int) == n);
            ordered_copy(bs,self.image(),n as int,n as int);
        }
        proof {
            pointer_store_sources(bs, self.image(), n as int, n as int, key as int, -1);
        }
        proof {
            record_motion(bh, h0.len() as int, self.history@.last(), bs, self.image(), true, key as int, n as int, n as int, -1);
        }
        proof { durability::safe_step(h0,s0,bh,bs,self.history@.last(),original,target); }
        let prev = self.ptr_at(n);
        if n > 0 {
            assert(self.ptrs()[n as int] == original_values[n as int-1]);
            assert(original_values[n as int-1] != 0);
        }
        assert(prev != 0);
        // Figure 1 step (3): duplicate the last pointer, masking the slack key.
        let ghost bh = self.history@;
        let ghost bs = self.image();
        self.write_value(n, prev);
        let ghost source = self.ptrs().take(limit as int + 1);
        proof {
            assert(self.keys().take(limit as int) =~= old_keys + seq![self.keys()[n as int]]);
            assert(source =~= old_ptrs + seq![old_ptrs.last()]);
            extend_masked(old_keys, old_ptrs, self.keys()[n as int]);
            assert(self.content(limit as int) == original);
            assert forall |i: int| 0 <= i <= limit implies #[trigger] self.ptrs()[i] != 0 by {
                if i == limit { assert(self.ptrs()[i] == prev); }
                else if i == 0 { assert(self.ptrs()[i] == self.leftmost); }
                else {
                    assert(self.ptrs()[i] == old_ptrs[i]);
                    assert(old_ptrs[i] == original_values[i-1]);
                    assert(original_values[i-1] != 0);
                }
            }
            assert forall |i: int, j: int| 0 <= i < j <= limit
                && #[trigger] self.ptrs()[i] == #[trigger] self.ptrs()[j]
                implies i == n && j == n + 1 by {
                if j <= n { assert(self.ptrs()[i] == old_ptrs[i] && self.ptrs()[j] == old_ptrs[j]); }
                else if i != n { assert(self.ptrs()[i] == old_ptrs[i] && self.ptrs()[j] == old_ptrs[n as int]); }
            }
        }
        assert(durability::active(self.image(),limit as int));
        proof { durability::active_view(self.image(),limit as int); durability::shape_gap(self.image(),limit as int,n as int); }
        proof {
            gap_width(self.image(),limit as int,n as int);
            assert(active_width(bs,n as int) == n);
            ordered_copy(bs,self.image(),n as int,n as int);
        }
        proof {
            pointer_store_sources(bs, self.image(), n as int, limit as int, key as int, -1);
        }
        proof {
            record_motion(bh, h0.len() as int, self.history@.last(), bs, self.image(), true, key as int, n as int, limit as int, -1);
        }
        proof { durability::safe_step(h0,s0,bh,bs,self.history@.last(),original,target); }
        let ghost bh = self.history@;
        let ghost bs = self.image();
        self.shift_right_gap(limit, pos, Ghost(key as int));
        proof {
            join_motion(bh,self.history@,h0.len() as int,true,key as int);
            durability::safe_block(h0,s0,bh,bs,self.history@,self.image(),original,target,original);
            durability::active_view(self.image(),limit as int);
        }
        assert(padding_keys(self.image(),limit as int)) by {
            assert forall |i: int| limit <= i < self.keys().len()
                implies #[trigger] self.keys()[i] == u64::MAX by {
                let j = i - limit;
                assert(0 <= j < self.keys().skip(limit as int).len());
                assert(self.keys().skip(limit as int)[j] == self.keys()[i]);
                assert(bs.keys.skip(limit as int)[j] == bs.keys[i]);
                assert(self.keys()[i] == bs.keys[i]);
                assert(bs.keys[i] == s0.keys[i]);
            }
        }
        assert(self.values().skip(limit as int)[0] == 0);
        assert(self.values()[limit as int] == 0);
        let ghost k = self.keys().take(limit as int);
        let ghost p = self.ptrs().take(limit as int + 1);
        proof {
            assert forall |i: int| 0 <= i <= limit implies #[trigger] self.ptrs()[i] != value by {
                assert(source.contains(self.ptrs()[i]));
                let j = choose |j: int| 0 <= j < source.len() && source[j] == self.ptrs()[i];
                if j <= n { assert(source[j] == old_ptrs[j]); }
                else { assert(source[j] == old_ptrs[n as int]); }
            }
            assert forall |i: int| 0 <= i < pos implies #[trigger] p[i] != p[i + 1] by {
                assert(self.ptrs()[i] == p[i] && self.ptrs()[i + 1] == p[i + 1]);
            }
            if pos + 1 < limit { assert(p[pos as int + 1] != p[pos as int + 2]); }
            shift::insert_commit(k, p, pos as int, key as int, value as int);
            inserted_at_rank(k, p, pos as int, key as int, value as int);
            publication_order(self.image(),limit as int,pos as int,key as int,value as int,target);
            if pos + 1 < limit {
                assert(self.keys()[pos as int] == self.keys()[pos as int+1]);
                assert(key <= self.keys()[pos as int]);
            }
        }
        let ghost full_keys = self.keys();
        let ghost bh = self.history@;
        let ghost bs = self.image();
        self.write_key(pos, key);
        proof { take_update(full_keys, limit as int, pos as int, key as int); }
        assert(self.content(limit as int) == original);
        assert(durability::active(self.image(),limit as int));
        proof { durability::active_view(self.image(),limit as int); durability::shape_gap(self.image(),limit as int,pos as int); }
        proof {
            gap_width(bs,limit as int,pos as int);
            gap_width(self.image(),limit as int,pos as int);
            assert(self.image() == durability::set_key(bs,pos as int,key as int));
            assert(ordered_prefix(self.image(),limit as int));
        }
        proof {
            key_store_sources(bs, self.image(), limit as int, key as int, pos as int, -1);
        }
        proof {
            record_motion(bh, h0.len() as int, self.history@.last(), bs, self.image(), true, key as int, limit as int, limit as int, -1);
        }
        proof { durability::safe_step(h0,s0,bh,bs,self.history@.last(),original,target); }
        let ghost full_ptrs = self.ptrs();
        let ghost bh = self.history@;
        let ghost bs = self.image();
        self.write_ptr(pos + 1, value);
        proof {
            take_update(full_ptrs, limit as int + 1, pos as int + 1, value as int);
            publish_unique(full_ptrs, pos as int, limit as int, value as int);
        }
        self.count = limit;
        assert forall |i: int| 0 <= i < self.count implies #[trigger] self.values()[i] != 0 by {
            if i != pos { assert(self.ptrs()[i + 1] == full_ptrs[i + 1]); }
        }
        assert(self.values()[limit as int] == 0);
        proof { self.image_at_count(); durability::shape_normal(self.image(),self.count as int); }
        proof {
            gap_width(bs,limit as int,pos as int);
            ordered_copy(bs,self.image(),limit as int,limit as int);
        }
        proof {
            pointer_store_sources(bs, self.image(), limit as int, limit as int, key as int, -1);
        }
        proof {
            record_motion(bh, h0.len() as int, self.history@.last(), bs, self.image(), true, key as int, limit as int, limit as int, -1);
        }
        proof { durability::safe_step(h0,s0,bh,bs,self.history@.last(),original,target); }
        self.storage.flush_pending();

    }

    #[verifier::rlimit(25)]
    fn shift_left_gap(&mut self, limit: usize, pos: usize)
        requires old(self).storage_inv(), 1 <= limit < old(self).storage@.keys.len(), pos < limit,
            old(self).values()[limit as int] == 0,
            old(self).ptrs()[pos as int] == old(self).ptrs()[pos as int + 1],
            unique_gap(old(self).ptrs(), pos as int, limit as int),
            forall |i: int| 0 <= i <= limit ==> #[trigger] old(self).ptrs()[i] != 0,
        ensures null_keys(old(self).image()) ==> null_keys(self.image()),
            self.keys().skip(limit as int) == old(self).keys().skip(limit as int),
            ordered_prefix(old(self).image(),active_width(old(self).image(),limit as int)) ==> ordered_prefix(self.image(),active_width(self.image(),limit as int)),
            ordered_prefix(old(self).image(),active_width(old(self).image(),limit as int)) ==> history_motion(self.history@,old(self).history@.len() as int,false,-1),
            durability::active(self.image(),limit as int),
            durability::preserves(self.history@,old(self).history@.len() as int,old(self).content(limit as int)),
            durability::extends(old(self).history@,old(self).image(),self.history@,self.image()),
            durability::preserves_bounded(self.history@,old(self).history@.len() as int,
                limit as int,old(self).content(limit as int)),
            self.storage_inv(), self.storage.id() == old(self).storage.id(),
            self.keys().len() == old(self).keys().len(),
            self.content(limit as int) == old(self).content(limit as int),
            self.ptrs()[limit as int - 1] == self.ptrs()[limit as int],
            unique_gap(self.ptrs(), limit as int - 1, limit as int),
            forall |i: int| 0 <= i <= limit ==> #[trigger] self.ptrs()[i] != 0,
            self.count == old(self).count, self.epoch == old(self).epoch, self.storage.epoch() == old(self).storage.epoch(),
                self.keys().len() == old(self).keys().len(),
            self.leftmost == old(self).leftmost,
    {
        assert(durability::active(self.image(),limit as int));
        proof { empty_motion(self.history@,false,-1); }
        proof { durability::shape_gap(self.image(),limit as int,pos as int); }
        let ghost h0 = self.history@;
        let ghost s0 = self.image();
        let ghost check_order = ordered_prefix(s0,active_width(s0,limit as int));
        proof { durability::extends_refl(h0,s0); }
        let ghost original = self.content(limit as int);
        let ghost records = self.storage.id();
        let mut gap = pos;
        while gap < limit - 1
            invariant null_keys(old(self).image()) ==> null_keys(self.image()),
                self.keys().skip(limit as int) == old(self).keys().skip(limit as int),
                s0 == old(self).image(),
                check_order == ordered_prefix(s0,active_width(s0,limit as int)),
                check_order ==> ordered_prefix(self.image(),active_width(self.image(),limit as int)),
                check_order ==> history_motion(self.history@,h0.len() as int,false,-1),
                durability::physical_shape(self.image()),
                durability::active(self.image(),limit as int),
                durability::extends(h0,s0,self.history@,self.image()),
                durability::preserves_bounded(self.history@,h0.len() as int,limit as int,original),
                self.storage_inv(), self.storage.id() == records,
                self.keys().len() == old(self).keys().len(),
                pos <= gap < limit <= self.storage@.keys.len(),
                self.content(limit as int) == original,
                self.ptrs()[gap as int] == self.ptrs()[gap as int + 1],
                unique_gap(self.ptrs(), gap as int, limit as int),
                forall |i: int| 0 <= i <= limit ==> #[trigger] self.ptrs()[i] != 0,
                self.count == old(self).count, self.epoch == old(self).epoch, self.storage.epoch() == old(self).storage.epoch(),
                self.keys().len() == old(self).keys().len(),
                self.leftmost == old(self).leftmost,
            decreases limit - gap,
        {
            let ghost k = self.keys().take(limit as int);
            let ghost p = self.ptrs().take(limit as int + 1);
            let key = self.key_at(gap + 1);
            let value = self.ptr_at(gap + 2);
            proof { shift::delete_window(k, p, gap as int); }
            let ghost full_keys = self.keys();
            let ghost bh = self.history@;
            let ghost bs = self.image();
            self.write_key(gap, key);
            assert(self.keys().skip(limit as int) =~= bs.keys.skip(limit as int));
            proof { take_update(full_keys, limit as int, gap as int, key as int); }
            assert(self.content(limit as int) == original);
            assert(durability::active(self.image(),limit as int));
            proof { durability::shape_gap(self.image(),limit as int,gap as int); }
            proof {
                if check_order {
                    gap_width(bs,limit as int,gap as int);
                    gap_width(self.image(),limit as int,gap as int);
                    assert(bs.keys[gap as int] <= key);
                    if gap > 0 { assert(bs.keys[gap as int-1] <= bs.keys[gap as int]); }
                    ordered_update(bs,gap as int,key as int,limit as int);
                }
            }
            proof { if check_order { key_store_sources(bs,self.image(),limit as int,-1,gap as int,gap as int+1); } }
            proof { if check_order { record_motion(bh,h0.len() as int,self.history@.last(),self.image(),bs,false,-1,limit as int,limit as int,-1); } }
            proof { durability::append_bounded(h0,s0,bh,bs,self.history@.last(),limit as int,original); }

            let ghost full_ptrs = self.ptrs();
            proof { move_unique_gap_right(full_ptrs, gap as int, limit as int); }
            let ghost bh = self.history@;
            let ghost bs = self.image();
            self.write_ptr(gap + 1, value);
            proof { take_update(full_ptrs, limit as int + 1, gap as int + 1, value as int); }
            assert forall |i: int| 0 <= i <= limit implies #[trigger] self.ptrs()[i] != 0 by {
                if i != gap + 1 { assert(self.ptrs()[i] == full_ptrs[i]); }
            }
            assert(self.content(limit as int) == original);
            assert(durability::active(self.image(),limit as int));
            proof { durability::shape_gap(self.image(),limit as int,gap as int+1); }
            proof {
                if check_order {
                    gap_width(bs,limit as int,gap as int);
                    gap_width(self.image(),limit as int,gap as int+1);
                    ordered_copy(bs,self.image(),limit as int,active_width(self.image(),limit as int));
                }
            }
            proof { if check_order { pointer_store_sources(bs,self.image(),limit as int,limit as int,-1,-1); } }
            proof { if check_order { record_motion(bh,h0.len() as int,self.history@.last(),self.image(),bs,false,-1,limit as int,limit as int,gap as int); } }
            proof { durability::append_bounded(h0,s0,bh,bs,self.history@.last(),limit as int,original); }
            gap = gap + 1;
        }
        proof { durability::bounded_preserves(self.history@,h0.len() as int,limit as int,original); }
    }

    fn delete_at(&mut self, pos: usize)
        requires old(self).normalized(), old(self).is_sorted(), pos < old(self).count, old(self).epoch < u64::MAX,
        ensures history_motion(self.history@,old(self).history@.len() as int,false,-1),
            durability::extends(old(self).history@,old(self).image(),self.history@,self.image()),
            durability::old_or_new(self.history@,old(self).history@.len() as int,old(self).model(),self.model()),
            self.keys().len() == old(self).keys().len(),
            self.normalized(), self.storage.id() == old(self).storage.id(),
            self.count == old(self).count - 1,
            self.epoch == if old(self).epoch % 2 == 0 { old(self).epoch + 1 } else { old(self).epoch as int },
            self.epoch % 2 == 1, self.leftmost == old(self).leftmost,
            self.model() == old(self).model().take(pos as int) + old(self).model().skip(pos as int + 1),
    {
        proof { empty_motion(self.history@,false,-1); }
        proof { reveal(FastNode::normalized); reveal(FastNode::shaped); }
        let n = self.count;
        let ghost h0 = self.history@;
        let ghost s0 = self.image();
        let ghost original = self.model();
        let ghost target = original.take(pos as int) + original.skip(pos as int+1);
        proof { self.image_at_count(); durability::shape_normal(self.image(),self.count as int); durability::extends_refl(h0,s0); }
        proof { self.model_elements(); normalized_order(self.image(),original,n as int); }
        let ghost k = self.keys().take(n as int);
        let ghost p = self.ptrs().take(n as int + 1);
        let ghost original_values = self.values();
        assert forall |j: int| 0 <= j < n implies #[trigger] original_values[j] != 0 by { }
        proof {
            assert forall |i: int, j: int| 0 <= i < j < p.len()
                implies #[trigger] p[i] != #[trigger] p[j] by {
                assert(p[i] == self.ptrs()[i] && p[j] == self.ptrs()[j]);
            }
            deleted_at_rank(k, p, pos as int);
        }
        let epoch = self.storage.read_epoch();
        self.epoch = if epoch % 2 == 0 { self.storage.advance_epoch() } else { epoch };
        assert(self.storage.epoch() % 2 == 1);
        let prev = self.ptr_at(pos);
        if pos > 0 {
            assert(self.ptrs()[pos as int] == original_values[pos as int-1]);
            assert(original_values[pos as int-1] != 0);
        }
        assert(prev != 0);
        let ghost full_ptrs = self.ptrs();
        let ghost bh = self.history@;
        let ghost bs = self.image();
        self.write_ptr(pos + 1, prev);
        proof {
            take_update(full_ptrs, n as int + 1, pos as int + 1, prev as int);
            assert forall |i: int, j: int| 0 <= i < j <= n
                && #[trigger] self.ptrs()[i] == #[trigger] self.ptrs()[j]
                implies i == pos && j == pos + 1 by {
                if i == pos + 1 { assert(full_ptrs[pos as int] == full_ptrs[j]); }
                else if j == pos + 1 && i != pos { assert(full_ptrs[i] == full_ptrs[pos as int]); }
                else if j != pos + 1 { assert(full_ptrs[i] == full_ptrs[j]); }
            }
            assert forall |i: int| 0 <= i <= n implies #[trigger] self.ptrs()[i] != 0 by {
                if i == pos + 1 { assert(self.ptrs()[i] == prev); }
                else if i == 0 { assert(self.ptrs()[i] == self.leftmost); }
                else {
                    assert(self.ptrs()[i] == p[i]);
                    assert(p[i] == original_values[i-1]);
                    assert(original_values[i-1] != 0);
                }
            }
        }
        assert(durability::active(self.image(),n as int));
        proof { durability::active_view(self.image(),n as int); durability::shape_gap(self.image(),n as int,pos as int); }
        proof {
            gap_width(self.image(),n as int,pos as int);
            ordered_copy(bs,self.image(),n as int,active_width(self.image(),n as int));
        }
        proof {
            pointer_store_sources(bs, self.image(), n as int, n as int, -1, -1);
        }
        proof {
            record_motion(bh, h0.len() as int, self.history@.last(), self.image(), bs, false, -1, n as int, n as int, -1);
        }
        proof { durability::safe_step(h0,s0,bh,bs,self.history@.last(),original,target); }
        let ghost remaining = self.content(n as int);
        let ghost bh = self.history@;
        let ghost bs = self.image();
        self.shift_left_gap(n, pos);
        proof {
            join_motion(bh,self.history@,h0.len() as int,false,-1);
            durability::safe_block(h0,s0,bh,bs,self.history@,self.image(),original,target,target);
            durability::active_view(self.image(),n as int);
        }
        assert(padding_keys(self.image(),n as int)) by {
            assert forall |i: int| n <= i < self.keys().len()
                implies #[trigger] self.keys()[i] == u64::MAX by {
                let j = i - n;
                assert(0 <= j < self.keys().skip(n as int).len());
                assert(self.keys().skip(n as int)[j] == self.keys()[i]);
                assert(bs.keys.skip(n as int)[j] == bs.keys[i]);
                assert(self.keys()[i] == bs.keys[i]);
                assert(bs.keys[i] == s0.keys[i]);
            }
        }
        proof { drop_masked_last(self.keys().take(n as int), self.ptrs().take(n as int + 1)); }
        assert(self.keys().take(n as int).take(n as int - 1) =~= self.keys().take(n as int - 1));
        assert(self.ptrs().take(n as int + 1).take(n as int) =~= self.ptrs().take(n as int));
        assert(self.content(n as int - 1) == remaining);
        let ghost short_keys = self.keys().take(n as int - 1);
        let ghost short_ptrs = self.ptrs().take(n as int);
        let ghost bh = self.history@;
        let ghost bs = self.image();
        self.write_unused_key(n-1, n);
        proof {
            gap_width(bs,n as int,n as int-1);
            gap_width(self.image(),n as int,n as int-1);
            key_store_sources(bs,self.image(),n as int,-1,n as int-1,-1);
            record_motion(bh,h0.len() as int,self.history@.last(),self.image(),bs,
                false,-1,n as int,n as int,-1);
            durability::safe_step(h0,s0,bh,bs,self.history@.last(),original,target);
        }
        let ghost before_seal = self.ptrs();
        assert(unique_gap(before_seal, n as int - 1, n as int));
        let ghost bh = self.history@;
        let ghost bs = self.image();
        self.write_value(n - 1, 0);
        self.count = n - 1;
        assert(self.keys().take(n as int - 1) =~= short_keys);
        assert(self.ptrs().take(n as int) =~= short_ptrs);
        assert forall |i: int| 0 <= i < self.count implies #[trigger] self.values()[i] != 0 by {
            assert(self.values()[i] == before_seal[i + 1]);
        }
        assert forall |i: int, j: int| 0 <= i < j <= self.count implies
            #[trigger] self.ptrs()[i] != #[trigger] self.ptrs()[j] by {
            assert(self.ptrs()[i] == before_seal[i] && self.ptrs()[j] == before_seal[j]);
        }
        proof { self.image_at_count(); durability::shape_normal(self.image(),self.count as int); }
        proof {
            gap_width(bs,n as int,n as int-1);
            ordered_copy(bs,self.image(),n as int-1,n as int-1);
        }
        proof {
            pointer_store_sources(bs, self.image(), n as int, n as int-1, -1, -1);
        }
        proof {
            record_motion(bh, h0.len() as int, self.history@.last(), self.image(), bs, false, -1, n as int-1, n as int, -1);
        }
        proof { durability::safe_step(h0,s0,bh,bs,self.history@.last(),original,target); }
        self.storage.flush_pending();

    }

    /// Attach an initialized PM region or a simulated crash snapshot.
    /// Logical validity must follow from its FAST history; header validation
    /// alone does not establish this precondition.
    pub fn from_storage(storage: Storage) -> (node: Self)
        requires storage.inv(), storage.clean(), recoverable_image(storage@),
        ensures node.normalized(), node.is_sorted(), node.epoch == 0,
            node.model() == durability::observe(storage@),
    {
        let leftmost = storage.leftmost();
        let mut node = FastNode { storage, leftmost, count: 0, epoch: 0,
            history: Ghost(Seq::empty()) };
        node.recover();
        node
    }

    pub fn new(capacity: usize, leftmost: u64) -> (node: Self)
        requires capacity < usize::MAX, leftmost != 0,
        ensures node.normalized(), node.is_sorted(), node.count == 0, node.epoch == 0,
            node.keys().len() == capacity + 1, node.leftmost == leftmost,
            node.model() == Seq::<(int,int)>::empty(),
    {
        let storage = Storage::new_mock(capacity, leftmost);
        let node = FastNode { storage, leftmost, count: 0, epoch: 0, history: Ghost(Seq::empty()) };
        proof { reveal(shift::visible); node.image_at_count(); }
        node
    }

    fn write_ptr(&mut self, i: usize, value: u64)
        requires old(self).storage_inv(), 1 <= i <= old(self).storage@.keys.len(),
            value != 0 || old(self).keys()[i as int-1] == u64::MAX,
        ensures durability::extends(old(self).history@, old(self).image(), self.history@, self.image()),
            self.history@ == old(self).history@.push(Store {
                before: old(self).image(), after: self.image(), index: i as int - 1, key: false, value: value as int }),
            self.storage_inv(), self.storage.id() == old(self).storage.id(),
            self.keys().len() == old(self).keys().len(),
            self.image() == durability::set_value(old(self).image(),i as int - 1,value as int),
            self.ptrs() == old(self).ptrs().update(i as int, value as int),
            self.values() == old(self).values().update(i as int - 1, value as int),
            self.keys() == old(self).keys(),
            self.count == old(self).count, self.epoch == old(self).epoch, self.storage.epoch() == old(self).storage.epoch(),
                self.keys().len() == old(self).keys().len(),
            self.leftmost == old(self).leftmost,
    {
        let ghost before = self.ptrs();
        self.write_value(i - 1, value);
        assert(self.ptrs() =~= before.update(i as int, value as int));
        proof { durability::extends_one(old(self).history@, Store { before: old(self).image(),
            after: self.image(), index: i as int - 1, key: false, value: value as int }); }
    }

    fn key_at(&self, i: usize) -> (value: u64)
        requires self.storage_inv(), i < self.keys().len(),
        ensures value == self.keys()[i as int],
    { self.storage.read_key(i) }

    fn value_at(&self, i: usize) -> (value: u64)
        requires self.storage_inv(), i < self.keys().len(),
        ensures value == self.values()[i as int],
    {
        let value = self.storage.read_value(i);
        assert(self.values()[i as int] == self.ptrs()[i as int + 1]);
        value
    }

    /// Rewrite a key beyond the live prefix, including a masked tail.
    fn write_unused_key(&mut self, i: usize, _count: usize)
        requires old(self).storage_inv(), i < old(self).keys().len(),
            durability::active(old(self).image(),_count as int),
            durability::physical_shape(old(self).image()),
            i >= _count || (i + 1 == _count
                && old(self).ptrs()[i as int] == old(self).ptrs()[i as int+1]),
        ensures self.storage_inv(), self.storage.id() == old(self).storage.id(),
            self.image() == durability::set_key(old(self).image(),i as int,u64::MAX as int),
            self.keys() == old(self).keys().update(i as int,u64::MAX as int),
            self.values() == old(self).values(),
            self.ptrs() == old(self).ptrs(),
            self.count == old(self).count, self.epoch == old(self).epoch, self.storage.epoch() == old(self).storage.epoch(),
            self.leftmost == old(self).leftmost,
            self.history@ == old(self).history@.push(Store {
                before: old(self).image(), after: self.image(), index: i as int,
                key: true, value: u64::MAX as int }),
            durability::event_valid(self.history@.last()), null_key_store(self.history@.last()),
            null_keys(old(self).image()) ==> null_keys(self.image()),
            durability::active(self.image(),_count as int),
            durability::physical_shape(self.image()),
            self.observed() == old(self).observed(),
            ordered_prefix(old(self).image(),active_width(old(self).image(),_count as int))
                ==> ordered_prefix(self.image(),active_width(self.image(),_count as int)),
    {
        let ghost before = self.image();
        self.write_key(i, u64::MAX);
        proof {
            let n = _count as int;
            let old_keys = before.keys.take(n);
            let new_keys = self.keys().take(n);
            let ptrs = before.ptrs.take(n+1);
            durability::active_view(before,n);
            durability::active_view(self.image(),n);
            if i < _count {
                assert(ptrs[n-1] == ptrs[n]);
                assert(new_keys.take(n-1) =~= old_keys.take(n-1));
                drop_masked_last(old_keys,ptrs);
                drop_masked_last(new_keys,ptrs);
            } else {
                assert(new_keys =~= old_keys);
            }
            assert forall |a: int,b: int| 0 <= a < b < active_width(self.image(),n)
                && ordered_prefix(before,active_width(before,n)) implies
                #[trigger] self.keys()[a] <= #[trigger] self.keys()[b] by {
                assert(a < i && b < i);
                assert(self.keys()[a] == before.keys[a] && self.keys()[b] == before.keys[b]);
            }
            let m = choose |m: int| durability::active(before,m) && (
                (forall |a: int,b: int| 0 <= a < b <= m ==>
                    #[trigger] before.ptrs[a] != #[trigger] before.ptrs[b])
                || (exists |g: int| 0 <= g < m && before.ptrs[g] == before.ptrs[g+1]
                    && unique_gap(before.ptrs,g,m)));
            same_occupied_count(before,n,m);
            if exists |g: int| 0 <= g < n && before.ptrs[g] == before.ptrs[g+1]
                && unique_gap(before.ptrs,g,n) {
                let g = choose |g: int| 0 <= g < n && before.ptrs[g] == before.ptrs[g+1]
                    && unique_gap(before.ptrs,g,n);
                durability::shape_gap(self.image(),n,g);
            } else {
                assert forall |a: int,b: int| 0 <= a < b <= n implies
                    #[trigger] self.ptrs()[a] != #[trigger] self.ptrs()[b] by {
                    assert(before.ptrs[a] != before.ptrs[b]);
                }
                durability::shape_normal(self.image(),n);
            }
        }
    }

    fn store_on_line(&mut self, i: usize, key: bool, value: u64)
        requires old(self).storage_inv(), i < old(self).keys().len(),
        ensures self.storage_inv(), self.storage.id() == old(self).storage.id(),
            self.storage.epoch() == old(self).storage.epoch(),
            self.leftmost == old(self).leftmost, self.count == old(self).count,
            self.epoch == old(self).epoch,
            self.image() == durability::store_event(old(self).image(), i as int, key, value as int).after,
            self.history@ == old(self).history@.push(
                durability::store_event(old(self).image(), i as int, key, value as int)),
            durability::extends(old(self).history@, old(self).image(), self.history@, self.image()),
            self.storage.durable_view() == old(self).storage.durable_view()
                || self.storage.durable_view() == self.image(),
    {
        let ghost before = self.image();
        let ghost h = self.history@;
        if let Some(pending) = self.storage.pending_record() {
            if !self.storage.on_record_line(pending, i) {
                self.storage.flush_record(pending);
            }
        }
        let ghost durable = self.storage.durable_view();
        let ghost event = durability::store_event(before, i as int, key, value as int);
        let ghost permitted = Set::new(|s: Image| s == durable || s == event.after);
        proof { durability::power_line_store(durable, event); }
        self.storage.write_word(i, key, value, Ghost(permitted));
        proof {
            *self.history.borrow_mut() = h.push(event);
            durability::extends_one(h, event);
        }
    }

    fn write_key(&mut self, i: usize, value: u64)
        requires old(self).storage_inv(), i < old(self).keys().len(),
            value == u64::MAX || old(self).ptrs()[i as int+1] != 0,
        ensures null_key_store(self.history@.last()),
            null_keys(old(self).image()) ==> null_keys(self.image()),
            durability::extends(old(self).history@, old(self).image(), self.history@, self.image()),
            self.history@ == old(self).history@.push(Store {
                before: old(self).image(), after: self.image(), index: i as int, key: true, value: value as int }),
            self.storage_inv(), self.storage.id() == old(self).storage.id(),
            self.keys().len() == old(self).keys().len(),
            self.image() == durability::set_key(old(self).image(),i as int,value as int),
            self.keys() == old(self).keys().update(i as int,value as int),
            self.values() == old(self).values(),
            self.ptrs() == old(self).ptrs(),
            self.count == old(self).count, self.epoch == old(self).epoch, self.storage.epoch() == old(self).storage.epoch(),
                self.keys().len() == old(self).keys().len(),
            self.leftmost == old(self).leftmost,
    {
        let ghost before = self.image();
        self.store_on_line(i, true, value);
        assert(self.values() =~= old(self).values());
        proof {
            if null_keys(before) { preserve_null_keys(self.history@.last()); }
        }
    }

    fn write_value(&mut self, i: usize, value: u64)
        requires old(self).storage_inv(), i < old(self).keys().len(),
            value != 0 || old(self).keys()[i as int] == u64::MAX,
        ensures null_key_store(self.history@.last()),
            null_keys(old(self).image()) ==> null_keys(self.image()),
            durability::extends(old(self).history@, old(self).image(), self.history@, self.image()),
            self.history@ == old(self).history@.push(Store {
                before: old(self).image(), after: self.image(), index: i as int, key: false, value: value as int }),
            self.storage_inv(), self.storage.id() == old(self).storage.id(),
            self.keys().len() == old(self).keys().len(),
            self.image() == durability::set_value(old(self).image(),i as int,value as int),
            self.values() == old(self).values().update(i as int,value as int),
            self.keys() == old(self).keys(),
            self.count == old(self).count, self.epoch == old(self).epoch, self.storage.epoch() == old(self).storage.epoch(),
                self.keys().len() == old(self).keys().len(),
            self.leftmost == old(self).leftmost,
    {
        let ghost before = self.image();
        self.store_on_line(i, false, value);
        assert(self.values() =~= old(self).values().update(i as int,value as int));
        proof {
            if null_keys(before) { preserve_null_keys(self.history@.last()); }
        }
    }
}
}

// Sequentially consistent callback model of the concurrent reader.
#[path = "directional.rs"]
pub mod directional;
