//! Single-node FAST traces and their PoWER crash interpretation. Hardware primitives are
//! specified in storage.rs; the FAST algorithms themselves are verified.
use vstd::prelude::*;
use super::shift;

verus! {
#[verifier::ext_equal]
pub struct Image { pub keys: Seq<int>, pub ptrs: Seq<int> }
#[verifier::ext_equal]
pub struct Store { pub before: Image, pub after: Image, pub index: int, pub key: bool, pub value: int }
pub open spec fn word(x: int) -> bool { 0 <= x <= u64::MAX }
pub open spec fn well_formed(s: Image) -> bool {
    &&& 0 < s.keys.len() <= usize::MAX
    &&& s.ptrs.len() == s.keys.len() + 1
    &&& 0 < s.ptrs[0] <= u64::MAX
    &&& forall |i: int| 0 <= i < s.keys.len() ==> word(#[trigger] s.keys[i])
    &&& forall |i: int| 0 <= i < s.ptrs.len() ==> word(#[trigger] s.ptrs[i])
}
pub open spec fn set_key(s: Image, i: int, value: int) -> Image {
    Image { keys: s.keys.update(i,value), ..s }
}
pub open spec fn set_value(s: Image, i: int, value: int) -> Image {
    Image { ptrs: s.ptrs.update(i + 1,value), ..s }
}
pub open spec fn view(keys: Seq<int>, ptrs: Seq<int>) -> Seq<(int,int)>
    decreases keys.len(),
{
    if keys.len() == 0 || ptrs[1] == 0 { Seq::empty() }
    else {
        let tail = view(keys.drop_first(), ptrs.drop_first());
        if ptrs[0] == ptrs[1] { tail } else { seq![(keys[0],ptrs[1])] + tail }
    }
}
pub open spec fn observe(s: Image) -> Seq<(int,int)> { view(s.keys,s.ptrs) }
pub open spec fn active(s: Image, n: int) -> bool {
    &&& s.ptrs.len() == s.keys.len() + 1
    &&& 0 <= n < s.keys.len()
    &&& s.ptrs[n + 1] == 0
    &&& forall |i: int| 0 <= i <= n ==> #[trigger] s.ptrs[i] != 0
}
pub open spec fn physical_shape(s: Image) -> bool {
    &&& well_formed(s)
    &&& exists |n: int| active(s,n) && (
        (forall |i: int,j: int| 0 <= i < j <= n ==> #[trigger] s.ptrs[i] != #[trigger] s.ptrs[j])
        || (exists |g: int| 0 <= g < n && s.ptrs[g] == s.ptrs[g+1]
            && super::unique_gap(s.ptrs,g,n)))
}
pub proof fn shape_normal(s: Image,n: int)
    requires well_formed(s),active(s,n),
        forall |i: int,j: int| 0 <= i < j <= n ==> #[trigger] s.ptrs[i] != #[trigger] s.ptrs[j],
    ensures physical_shape(s),
{ assert(exists |m: int| active(s,m) && (
    (forall |i: int,j: int| 0 <= i < j <= m ==> #[trigger] s.ptrs[i] != #[trigger] s.ptrs[j])
    || (exists |g: int| 0 <= g < m && s.ptrs[g] == s.ptrs[g+1] && super::unique_gap(s.ptrs,g,m)))) by {
    assert(active(s,n));
} }
pub proof fn shape_gap(s: Image,n: int,g: int)
    requires well_formed(s),active(s,n),0 <= g < n,s.ptrs[g] == s.ptrs[g+1],super::unique_gap(s.ptrs,g,n),
    ensures physical_shape(s),
{
    assert(exists |gap: int| 0 <= gap < n && s.ptrs[gap] == s.ptrs[gap+1] && super::unique_gap(s.ptrs,gap,n));
    assert(exists |m: int| active(s,m) && (
        (forall |i: int,j: int| 0 <= i < j <= m ==> #[trigger] s.ptrs[i] != #[trigger] s.ptrs[j])
        || (exists |gap: int| 0 <= gap < m && s.ptrs[gap] == s.ptrs[gap+1] && super::unique_gap(s.ptrs,gap,m))));
}
pub open spec fn event_valid(e: Store) -> bool {
    &&& well_formed(e.before) && well_formed(e.after)
    &&& 0 <= e.index < e.before.keys.len()
    &&& e.after == if e.key { set_key(e.before,e.index,e.value) }
        else { set_value(e.before,e.index,e.value) }
}
// The header occupies line zero. Each remaining 64-byte line holds four
// 16-byte records, including both words of each record.
pub open spec fn record_line(i: int) -> int { 1 + i / 4 }

pub open spec fn same_outside_line(a: Image, b: Image, line: int) -> bool {
    &&& a.keys.len() == b.keys.len()
    &&& a.ptrs.len() == b.ptrs.len()
    &&& a.ptrs[0] == b.ptrs[0]
    &&& forall |i: int| 0 <= i < a.keys.len() && record_line(i) != line ==>
        (#[trigger] a.keys[i]) == b.keys[i] && a.ptrs[i + 1] == b.ptrs[i + 1]
}

pub open spec fn line_image(before: Image, readable: Image, line: int) -> Image {
    Image {
        keys: Seq::new(before.keys.len(), |i: int|
            if record_line(i) == line { readable.keys[i] } else { before.keys[i] }),
        ptrs: Seq::new(before.ptrs.len(), |i: int|
            if i > 0 && record_line(i - 1) == line { readable.ptrs[i] } else { before.ptrs[i] }),
    }
}

pub open spec fn store_event(before: Image, i: int, key: bool, value: int) -> Store {
    Store { before, index: i, key, value,
        after: if key { set_key(before, i, value) } else { set_value(before, i, value) },
    }
}

// TSO orders the visible stores. A line writeback can advance persistence
// to that visible version, while leaving the other lines unchanged.
pub open spec fn power_crash(durable: Image, e: Store, image: Image) -> bool {
    image == durable || image == line_image(durable, e.after, record_line(e.index))
}

pub proof fn power_line_store(durable: Image, e: Store)
    requires event_valid(e), same_outside_line(durable, e.before, record_line(e.index)),
    ensures line_image(durable, e.after, record_line(e.index)) == e.after,
{
    let line = record_line(e.index);
    let written = line_image(durable, e.after, line);
    assert(written.keys =~= e.after.keys) by {
        assert forall |i: int| 0 <= i < written.keys.len() implies
            written.keys[i] == e.after.keys[i] by {
            if record_line(i) != line {
                assert(i != e.index);
                assert(durable.keys[i] == e.before.keys[i]);
            }
        }
    }
    assert(written.ptrs =~= e.after.ptrs) by {
        assert forall |i: int| 0 <= i < written.ptrs.len() implies
            written.ptrs[i] == e.after.ptrs[i] by {
            if i > 0 && record_line(i - 1) != line {
                assert(i - 1 != e.index);
                assert(durable.keys[i - 1] == e.before.keys[i - 1]);
            }
        }
    }
}

pub open spec fn preserves(h: Seq<Store>, start: int, value: Seq<(int,int)>) -> bool {
    0 <= start <= h.len() && forall |i: int| start <= i < h.len() ==> {
        &&& observe((#[trigger] h[i]).before) == value
        &&& observe(h[i].after) == value
    }
}
pub open spec fn old_or_new(h: Seq<Store>, start: int,
    old: Seq<(int,int)>, new: Seq<(int,int)>) -> bool {
    0 <= start <= h.len() && forall |i: int| start <= i < h.len() ==> {
        &&& event_valid(#[trigger] h[i])
        &&& physical_shape(h[i].before) && physical_shape(h[i].after)
        &&& (observe(h[i].before) == old || observe(h[i].before) == new)
        &&& (observe(h[i].after) == old || observe(h[i].after) == new)
    }
}
// With one dirty line, each writeback installs a visible trace prefix.
// The earlier prefix can remain durable across arbitrarily many stores.
pub open spec fn prefix_image(initial: Image, h: Seq<Store>, start: int, image: Image) -> bool {
    image == initial || exists |at: int| start <= at < h.len() && (#[trigger] h[at]).after == image
}

pub open spec fn power_crash_safe(initial: Image, h: Seq<Store>, start: int,
    old: Seq<(int,int)>, new: Seq<(int,int)>) -> bool {
    forall |image: Image| #[trigger] prefix_image(initial, h, start, image)
        ==> super::recoverable_image(image) && (observe(image) == old || observe(image) == new)
}

pub proof fn prove_power_crash_safe(initial: Image, h: Seq<Store>, start: int,
    old: Seq<(int,int)>, new: Seq<(int,int)>)
    requires old_or_new(h, start, old, new), super::sorted(old), super::sorted(new),
        super::recoverable_image(initial), observe(initial) == old,
    ensures power_crash_safe(initial, h, start, old, new),
{
    assert forall |image: Image| #[trigger] prefix_image(initial, h, start, image)
        implies super::recoverable_image(image)
            && (observe(image) == old || observe(image) == new) by {
        if image != initial {
            let at = choose |at: int| start <= at < h.len() && h[at].after == image;
            assert(event_valid(h[at]));
        }
    }
}

pub proof fn active_view(s: Image, n: int)
    requires active(s,n),
    ensures observe(s) == shift::visible(s.keys.take(n),s.ptrs.take(n+1)),
    decreases n,
{
    reveal(view); reveal(shift::visible);
    if n > 0 {
        let t = Image { keys: s.keys.drop_first(), ptrs: s.ptrs.drop_first() };
        assert forall |i: int| 0 <= i <= n - 1 implies #[trigger] t.ptrs[i] != 0 by {
            assert(t.ptrs[i] == s.ptrs[i+1]);
        }
        active_view(t,n-1);
        assert(s.keys.take(n).drop_first() =~= s.keys.drop_first().take(n-1));
        assert(s.ptrs.take(n+1).drop_first() =~= s.ptrs.drop_first().take(n));
    }
}
// Exact refinement of the word writes performed by an executable method.
pub open spec fn follows(initial: Image, events: Seq<Store>) -> bool
    decreases events.len(),
{
    if events.len() == 0 { true }
    else { events[0].before == initial && event_valid(events[0])
        && follows(events[0].after, events.drop_first()) }
}
pub open spec fn result(initial: Image, events: Seq<Store>) -> Image {
    if events.len() == 0 { initial } else { events.last().after }
}
pub open spec fn extends(h0: Seq<Store>, s0: Image, h1: Seq<Store>, s1: Image) -> bool {
    &&& h0.len() <= h1.len()
    &&& h1.take(h0.len() as int) == h0
    &&& follows(s0,h1.skip(h0.len() as int))
    &&& result(s0,h1.skip(h0.len() as int)) == s1
}
pub proof fn follows_concat(initial: Image, a: Seq<Store>, b: Seq<Store>)
    requires follows(initial,a), follows(result(initial,a),b),
    ensures follows(initial,a+b), result(initial,a+b) == result(result(initial,a),b),
    decreases a.len(),
{
    reveal(follows);
    if a.len() > 0 {
        assert((a+b).drop_first() =~= a.drop_first()+b);
        assert(result(a[0].after,a.drop_first()) == result(initial,a));
        follows_concat(a[0].after,a.drop_first(),b);
        if b.len() > 0 { assert((a+b).last() == b.last()); }
        else { assert((a+b).last() == a.last()); }
    }
}
pub proof fn extends_refl(h: Seq<Store>, s: Image)
    ensures extends(h,s,h,s),
{ assert(h.take(h.len() as int) =~= h); assert(h.skip(h.len() as int) =~= Seq::<Store>::empty()); }
pub proof fn extends_one(h: Seq<Store>, e: Store)
    requires event_valid(e),
    ensures extends(h,e.before,h.push(e),e.after),
{
    assert(h.push(e).take(h.len() as int) =~= h);
    assert(h.push(e).skip(h.len() as int) =~= seq![e]);
    reveal_with_fuel(follows,2);
}
pub proof fn extends_transitive(h0: Seq<Store>, s0: Image, h1: Seq<Store>, s1: Image,
    h2: Seq<Store>, s2: Image)
    requires extends(h0,s0,h1,s1), extends(h1,s1,h2,s2),
    ensures extends(h0,s0,h2,s2),
{
    let a = h1.skip(h0.len() as int);
    let b = h2.skip(h1.len() as int);
    assert(h2.take(h0.len() as int) =~= h0);
    assert(h2.skip(h0.len() as int) =~= a+b);
    follows_concat(s0,a,b);
}
pub proof fn follows_events_valid(initial: Image, h: Seq<Store>)
    requires follows(initial,h),
    ensures forall |i: int| 0 <= i < h.len() ==> event_valid(#[trigger] h[i]),
    decreases h.len(),
{
    reveal(follows);
    if h.len() > 0 {
        follows_events_valid(h[0].after,h.drop_first());
        assert forall |i: int| 0 <= i < h.len() implies event_valid(#[trigger] h[i]) by {
            if i > 0 { assert(h[i] == h.drop_first()[i-1]); }
        }
    }
}

pub open spec fn bounded(s: Image, n: int) -> Seq<(int,int)> {
    shift::visible(s.keys.take(n),s.ptrs.take(n+1))
}
pub open spec fn preserves_bounded(h: Seq<Store>, start: int, n: int,
    value: Seq<(int,int)>) -> bool {
    0 <= start <= h.len() && forall |i: int| start <= i < h.len() ==> {
        &&& active((#[trigger] h[i]).before,n)
        &&& active(h[i].after,n)
        &&& physical_shape(h[i].before) && physical_shape(h[i].after)
        &&& bounded(h[i].before,n) == value
        &&& bounded(h[i].after,n) == value
    }
}
pub proof fn append_bounded(h0: Seq<Store>, initial: Image, h: Seq<Store>, current: Image,
    e: Store, n: int, value: Seq<(int,int)>)
    requires extends(h0,initial,h,current), preserves_bounded(h,h0.len() as int,n,value),
        event_valid(e), e.before == current,
        active(e.before,n), active(e.after,n), physical_shape(e.before), physical_shape(e.after),
        bounded(e.before,n) == value, bounded(e.after,n) == value,
    ensures extends(h0,initial,h.push(e),e.after),
        preserves_bounded(h.push(e),h0.len() as int,n,value),
{
    extends_one(h,e);
    extends_transitive(h0,initial,h,current,h.push(e),e.after);
    assert forall |i: int| h0.len() <= i < h.push(e).len() implies {
        &&& active((#[trigger] h.push(e)[i]).before,n)
        &&& active(h.push(e)[i].after,n)
        &&& physical_shape(h.push(e)[i].before) && physical_shape(h.push(e)[i].after)
        &&& bounded(h.push(e)[i].before,n) == value
        &&& bounded(h.push(e)[i].after,n) == value
    } by { if i < h.len() { assert(h.push(e)[i] == h[i]); } }
}

pub proof fn bounded_preserves(h: Seq<Store>, start: int, n: int, value: Seq<(int,int)>)
    requires preserves_bounded(h,start,n,value),
    ensures preserves(h,start,value),
{
    assert forall |i: int| start <= i < h.len() implies {
        &&& observe((#[trigger] h[i]).before) == value
        &&& observe(h[i].after) == value
    } by { active_view(h[i].before,n); active_view(h[i].after,n); }
}

pub proof fn safe_step(h0: Seq<Store>, initial: Image, h: Seq<Store>, current: Image,
    e: Store, old: Seq<(int,int)>, new: Seq<(int,int)>)
    requires extends(h0,initial,h,current), old_or_new(h,h0.len() as int,old,new),
        event_valid(e), e.before == current, physical_shape(e.before), physical_shape(e.after),
        observe(e.before) == old || observe(e.before) == new,
        observe(e.after) == old || observe(e.after) == new,
    ensures extends(h0,initial,h.push(e),e.after),
        old_or_new(h.push(e),h0.len() as int,old,new),
{
    extends_one(h,e);
    extends_transitive(h0,initial,h,current,h.push(e),e.after);
    assert forall |i: int| h0.len() <= i < h.push(e).len() implies {
        &&& event_valid(#[trigger] h.push(e)[i])
        &&& physical_shape(h.push(e)[i].before) && physical_shape(h.push(e)[i].after)
        &&& (observe(h.push(e)[i].before) == old || observe(h.push(e)[i].before) == new)
        &&& (observe(h.push(e)[i].after) == old || observe(h.push(e)[i].after) == new)
    } by { if i < h.len() { assert(h.push(e)[i] == h[i]); } }
}
pub proof fn safe_block(h0: Seq<Store>, initial: Image, h: Seq<Store>, current: Image,
    h1: Seq<Store>, final_image: Image, old: Seq<(int,int)>, new: Seq<(int,int)>, value: Seq<(int,int)>)
    requires extends(h0,initial,h,current), old_or_new(h,h0.len() as int,old,new),
        extends(h,current,h1,final_image), preserves(h1,h.len() as int,value),
        forall |i: int| h.len() <= i < h1.len() ==> physical_shape((#[trigger] h1[i]).before) && physical_shape(h1[i].after),
        value == old || value == new,
    ensures extends(h0,initial,h1,final_image), old_or_new(h1,h0.len() as int,old,new),
{
    extends_transitive(h0,initial,h,current,h1,final_image);
    follows_events_valid(current,h1.skip(h.len() as int));
    assert forall |i: int| h0.len() <= i < h1.len() implies {
        &&& event_valid(#[trigger] h1[i])
        &&& physical_shape(h1[i].before) && physical_shape(h1[i].after)
        &&& (observe(h1[i].before) == old || observe(h1[i].before) == new)
        &&& (observe(h1[i].after) == old || observe(h1[i].after) == new)
    } by {
        if i < h.len() { assert(h1[i] == h[i]); }
        else { assert(h1[i] == h1.skip(h.len() as int)[i-h.len()]); }
    }
}

}
