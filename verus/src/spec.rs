//! FAST map and record-image specifications.
use vstd::prelude::*;
use super::{durability, shift};
use durability::Image;
use super::search_over_insert as reader;

verus! {

pub open spec fn recoverable_image(s: Image) -> bool {
    durability::physical_shape(s) && sorted(durability::observe(s))
}

pub proof fn take_update<T>(s: Seq<T>, limit: int, index: int, value: T)
    requires 0 <= index < limit <= s.len(),
    ensures s.update(index, value).take(limit) == s.take(limit).update(index, value),
{
    assert(s.update(index, value).take(limit) =~= s.take(limit).update(index, value));
}

pub proof fn extend_masked(keys: Seq<int>, ptrs: Seq<int>, garbage: int)
    requires ptrs.len() == keys.len() + 1,
    ensures shift::visible(keys + seq![garbage], ptrs + seq![ptrs.last()])
        == shift::visible(keys, ptrs),
    decreases keys.len(),
{
    reveal_with_fuel(shift::visible, 2);
    if keys.len() > 0 {
        extend_masked(keys.drop_first(), ptrs.drop_first(), garbage);
        assert((keys + seq![garbage]).drop_first() =~= keys.drop_first() + seq![garbage]);
        assert((ptrs + seq![ptrs.last()]).drop_first() =~= ptrs.drop_first() + seq![ptrs.drop_first().last()]);
    }
}

pub open spec fn unique_gap(p: Seq<int>, gap: int, limit: int) -> bool {
    forall |i: int, j: int| 0 <= i < j <= limit && #[trigger] p[i] == #[trigger] p[j]
        ==> i == gap && j == gap + 1
}
pub proof fn move_unique_gap(p: Seq<int>, gap: int, limit: int)
    requires 1 <= gap < limit < p.len(), unique_gap(p, gap, limit),
        p[gap] == p[gap + 1],
    ensures unique_gap(p.update(gap, p[gap - 1]), gap - 1, limit),
{
    let q = p.update(gap, p[gap - 1]);
    assert forall |i: int, j: int| 0 <= i < j <= limit
        && #[trigger] q[i] == #[trigger] q[j] implies i == gap - 1 && j == gap by {
        if i == gap {
            assert(p[gap - 1] == p[j]);
        } else if j == gap {
            if i != gap - 1 { assert(p[i] == p[gap - 1]); }
        } else { assert(p[i] == p[j]); }
    }
}

pub proof fn inserted_at_rank(keys: Seq<int>, p: Seq<int>, pos: int, key: int, value: int)
    requires p.len() == keys.len() + 1, 0 <= pos < keys.len(), p[pos] == p[pos + 1],
        forall |i: int| 0 <= i < pos ==> #[trigger] p[i] != p[i + 1],
    ensures shift::inserted_view(keys, p, pos, key, value)
        == shift::visible(keys, p).take(pos) + seq![(key, value)] + shift::visible(keys, p).skip(pos),
        shift::visible(keys, p).len() >= pos,
    decreases pos,
{
    reveal(shift::visible);
    reveal(shift::inserted_view);
    if pos > 0 {
        let tail = shift::visible(keys.drop_first(), p.drop_first());
        assert forall |i: int| 0 <= i < pos - 1 implies
            #[trigger] p.drop_first()[i] != p.drop_first()[i + 1] by {
            assert(p.drop_first()[i] == p[i + 1]);
            assert(p.drop_first()[i + 1] == p[i + 2]);
        }
        inserted_at_rank(keys.drop_first(), p.drop_first(), pos - 1, key, value);
        assert((seq![(keys[0], p[1])] + tail).take(pos)
            =~= seq![(keys[0], p[1])] + tail.take(pos - 1));
        assert((seq![(keys[0], p[1])] + tail).skip(pos) =~= tail.skip(pos - 1));
    }
    assert(shift::inserted_view(keys, p, pos, key, value)
        =~= shift::visible(keys, p).take(pos) + seq![(key, value)] + shift::visible(keys, p).skip(pos));
}

pub proof fn unmasked_length(keys: Seq<int>, p: Seq<int>)
    requires p.len() == keys.len() + 1,
        forall |i: int| 0 <= i < keys.len() ==> #[trigger] p[i] != p[i + 1],
    ensures shift::visible(keys, p).len() == keys.len(),
        forall |i: int| 0 <= i < keys.len() ==>
            #[trigger] shift::visible(keys, p)[i] == (keys[i], p[i + 1]),
    decreases keys.len(),
{
    reveal(shift::visible);
    if keys.len() > 0 {
        assert forall |i: int| 0 <= i < keys.drop_first().len()
            implies #[trigger] p.drop_first()[i] != p.drop_first()[i + 1] by {
            assert(p.drop_first()[i] == p[i + 1]);
            assert(p.drop_first()[i + 1] == p[i + 2]);
        }
        unmasked_length(keys.drop_first(), p.drop_first());
        let tail = shift::visible(keys.drop_first(), p.drop_first());
        assert forall |i: int| 0 <= i < keys.len() implies
            #[trigger] shift::visible(keys, p)[i] == (keys[i], p[i + 1]) by {
            if i > 0 {
                assert(shift::visible(keys, p)[i] == tail[i - 1]);
                assert(keys[i] == keys.drop_first()[i - 1]);
                assert(p[i + 1] == p.drop_first()[i]);
            }
        }
    }
}

pub open spec fn sorted(m: Seq<(int, int)>) -> bool {
    forall |i: int, j: int| 0 <= i < j < m.len() ==> #[trigger] m[i].0 < #[trigger] m[j].0
}
pub open spec fn lookup(m: Seq<(int, int)>, key: int) -> int
    decreases m.len(),
{
    if m.len() == 0 { 0 }
    else if m[0].0 == key { m[0].1 } else { lookup(m.drop_first(), key) }
}
pub proof fn lookup_missing(m: Seq<(int, int)>, key: int)
    requires forall |i: int| 0 <= i < m.len() ==> #[trigger] m[i].0 != key,
    ensures lookup(m, key) == 0,
    decreases m.len(),
{
    reveal(lookup);
    if m.len() > 0 {
        assert forall |i: int| 0 <= i < m.drop_first().len()
            implies #[trigger] m.drop_first()[i].0 != key by {
            assert(m.drop_first()[i] == m[i + 1]);
        }
        lookup_missing(m.drop_first(), key);
    }
}
pub proof fn lookup_unique(m: Seq<(int, int)>, i: int)
    requires sorted(m), 0 <= i < m.len(),
    ensures lookup(m, m[i].0) == m[i].1,
    decreases i,
{
    reveal(lookup);
    if i > 0 {
        assert forall |j: int, k: int| 0 <= j < k < m.drop_first().len()
            implies #[trigger] m.drop_first()[j].0 < #[trigger] m.drop_first()[k].0 by {
            assert(m.drop_first()[j] == m[j + 1] && m.drop_first()[k] == m[k + 1]);
        }
        assert(m[0].0 < m[i].0);
        lookup_unique(m.drop_first(), i - 1);
    }
}

pub proof fn sorted_insert(m: Seq<(int, int)>, pos: int, key: int, value: int)
    requires sorted(m), 0 <= pos <= m.len(),
        pos > 0 ==> m[pos - 1].0 < key, pos < m.len() ==> key < m[pos].0,
    ensures sorted(m.take(pos) + seq![(key, value)] + m.skip(pos)),
{
    let out = m.take(pos) + seq![(key, value)] + m.skip(pos);
    assert forall |i: int, j: int| 0 <= i < j < out.len()
        implies #[trigger] out[i].0 < #[trigger] out[j].0 by {
        if i == pos {
            assert(out[j] == m[j - 1]);
            if j - 1 > pos { assert(m[pos].0 < m[j - 1].0); }
        } else if j == pos {
            assert(out[i] == m[i]);
            if i < pos - 1 { assert(m[i].0 < m[pos - 1].0); }
        } else {
            let a = if i < pos { i } else { i - 1 };
            let b = if j < pos { j } else { j - 1 };
            assert(out[i] == m[a] && out[j] == m[b]);
            assert(m[a].0 < m[b].0);
        }
    }
}
pub proof fn sorted_delete(m: Seq<(int, int)>, pos: int)
    requires sorted(m), 0 <= pos < m.len(),
    ensures sorted(m.take(pos) + m.skip(pos + 1)),
{
    let out = m.take(pos) + m.skip(pos + 1);
    assert forall |i: int, j: int| 0 <= i < j < out.len()
        implies #[trigger] out[i].0 < #[trigger] out[j].0 by {
        let a = if i < pos { i } else { i + 1 };
        let b = if j < pos { j } else { j + 1 };
        assert(out[i] == m[a] && out[j] == m[b]);
        assert(m[a].0 < m[b].0);
    }
}

pub proof fn publish_unique(p: Seq<int>, pos: int, limit: int, value: int)
    requires 0 <= pos < limit < p.len(), unique_gap(p, pos, limit),
        forall |i: int| 0 <= i <= limit ==> #[trigger] p[i] != value,
    ensures forall |i: int, j: int| 0 <= i < j <= limit ==>
        #[trigger] p.update(pos + 1, value)[i] != #[trigger] p.update(pos + 1, value)[j],
{
    let q = p.update(pos + 1, value);
    assert forall |i: int, j: int| 0 <= i < j <= limit implies
        #[trigger] q[i] != #[trigger] q[j] by {
        if i != pos + 1 && j != pos + 1 {
            assert(q[i] == p[i] && q[j] == p[j]);
        }
    }
}

pub proof fn move_unique_gap_right(p: Seq<int>, gap: int, limit: int)
    requires 0 <= gap < limit - 1 < p.len() - 1, unique_gap(p, gap, limit),
        p[gap] == p[gap + 1],
    ensures unique_gap(p.update(gap + 1, p[gap + 2]), gap + 1, limit),
{
    let q = p.update(gap + 1, p[gap + 2]);
    assert forall |i: int, j: int| 0 <= i < j <= limit
        && #[trigger] q[i] == #[trigger] q[j] implies i == gap + 1 && j == gap + 2 by {
        if i == gap + 1 {
            if j != gap + 2 { assert(p[gap + 2] == p[j]); }
        } else if j == gap + 1 { assert(p[i] == p[gap + 2]); }
        else { assert(p[i] == p[j]); }
    }
}

pub proof fn deleted_at_rank(keys: Seq<int>, p: Seq<int>, pos: int)
    requires p.len() == keys.len() + 1, 0 <= pos < keys.len(),
        forall |i: int, j: int| 0 <= i < j < p.len() ==> #[trigger] p[i] != #[trigger] p[j],
    ensures shift::visible(keys, p.update(pos + 1, p[pos]))
        == shift::visible(keys, p).take(pos) + shift::visible(keys, p).skip(pos + 1),
{
    let q = p.update(pos + 1, p[pos]);
    shift::delete_commit(keys, p, pos);
    assert forall |i: int| 0 <= i < pos implies #[trigger] q[i] != q[i + 1] by {
        assert(q[i] == p[i] && q[i + 1] == p[i + 1]);
    }
    inserted_at_rank(keys, q, pos, keys[pos], p[pos + 1]);
    let remaining = shift::visible(keys, q);
    let old = shift::visible(keys, p);
    assert(old.take(pos) =~= remaining.take(pos));
    assert(old.skip(pos + 1) =~= remaining.skip(pos));
    assert(remaining.take(pos) + remaining.skip(pos) =~= remaining);
}

pub proof fn drop_masked_last(keys: Seq<int>, p: Seq<int>)
    requires keys.len() > 0, p.len() == keys.len() + 1,
        p[p.len() - 1] == p[p.len() - 2],
    ensures shift::visible(keys, p)
        == shift::visible(keys.take(keys.len() as int - 1), p.take(p.len() as int - 1)),
{
    let k = keys.take(keys.len() as int - 1);
    let q = p.take(p.len() as int - 1);
    assert(keys =~= k + seq![keys.last()]);
    assert(p =~= q + seq![q.last()]);
    extend_masked(k, q, keys.last());
}


/// The writer publishes the new parity before its first record store.
pub open spec fn operation_epoch(before: u64, after: u64, insert: bool, done: bool) -> bool {
    after as int == if done && (before % 2 == 0) != insert {
        before as int + 1
    } else {
        before as int
    }
}

/// An observation-to-observation step in a fixed direction epoch.
pub open spec fn writer_transition<const N: usize, const P: usize>(
    a: reader::Node<N,P>, b: reader::Node<N,P>, epoch: u64, excluded: u64,
) -> bool {
    &&& a.direction == epoch && b.direction == epoch
    &&& if epoch % 2 == 0 { reader::transition(a,b,excluded) }
        else { super::search_over_delete::transition(a,b,excluded) }
}

/// Adjacent writer events. A direction change publishes only the counter,
/// before any record stores in the new epoch.
pub open spec fn writer_event<const N: usize, const P: usize>(
    a: reader::Node<N,P>, b: reader::Node<N,P>, excluded: u64,
) -> bool {
    &&& reader::wf(a) && reader::wf(b)
    &&& reader::excludes(a,excluded) && reader::excludes(b,excluded)
    &&& if a.direction == b.direction {
        writer_transition(a,b,a.direction,excluded)
    } else {
        b.direction as int == a.direction as int + 1
            && a.keys@ == b.keys@ && a.ptrs@ == b.ptrs@
    }
}

/// A reader can sample after any number of writer events, including zero.
/// Equal sampled counters require the corresponding directional rules.
#[verifier::opaque]
pub open spec fn sampled_trace<const N: usize, const P: usize>(
    s: Seq<reader::Node<N,P>>, excluded: u64, key: u64,
) -> bool {
    &&& reader::clean_trace(s,key)
    &&& forall |i: int| 0 <= i < s.len() ==>
        reader::wf(#[trigger] s[i]) && reader::excludes(s[i],excluded)
    &&& forall |i: int| 0 <= i < s.len()-1 ==>
        s[i].direction <= s[i+1].direction
        && (s[i].direction == s[i+1].direction ==>
            writer_transition(#[trigger] s[i],s[i+1],s[i].direction,excluded))
}

pub proof fn counter_monotone<const N: usize, const P: usize>(
    s: Seq<reader::Node<N,P>>, a: int, b: int,
)
    requires 0 <= a <= b < s.len(),
        forall |i: int| 0 <= i < s.len()-1 ==> (#[trigger] s[i]).direction <= s[i+1].direction,
    ensures s[a].direction <= s[b].direction,
    decreases b-a,
{
    if a < b {
        counter_monotone(s,a,b-1);
        assert(s[b-1].direction <= s[b].direction);
    }
}

pub proof fn writer_interval<const N: usize, const P: usize>(
    s: Seq<reader::Node<N,P>>, a: int, b: int, excluded: u64,
)
    requires 0 <= a <= b < s.len(), reader::wf(s[a]), reader::excludes(s[a],excluded),
        forall |i: int| 0 <= i < s.len()-1 ==> writer_event(#[trigger] s[i],s[i+1],excluded),
    ensures s[a].direction <= s[b].direction,
        s[a].direction == s[b].direction ==> writer_transition(s[a],s[b],s[a].direction,excluded),
    decreases b-a,
{
    if a == b {
        reader::transition_reflexive(s[a],excluded);
    } else {
        writer_interval(s,a,b-1,excluded);
        assert(writer_event(s[b-1],s[b],excluded));
        if s[a].direction == s[b].direction {
            if s[a].direction % 2 == 0 {
                reader::transition_transitive(s[a],s[b-1],s[b],excluded);
            } else {
                super::search_over_delete::transition_transitive(s[a],s[b-1],s[b],excluded);
            }
        }
    }
}

pub proof fn sample_writer_history<const N: usize, const P: usize>(
    s: Seq<reader::Node<N,P>>, indices: Seq<int>, excluded: u64, key: u64,
)
    requires reader::clean_trace(s,key),
        forall |i: int| 0 <= i < s.len() ==> reader::wf(#[trigger] s[i]) && reader::excludes(s[i],excluded),
        forall |i: int| 0 <= i < s.len()-1 ==> writer_event(#[trigger] s[i],s[i+1],excluded),
        forall |i: int| 0 <= i < indices.len() ==> 0 <= #[trigger] indices[i] < s.len(),
        forall |i: int| 0 <= i < indices.len()-1 ==> #[trigger] indices[i] <= indices[i+1],
    ensures sampled_trace(indices.map_values(|i: int| s[i]),excluded,key),
{
    reveal(sampled_trace);
    let sampled = indices.map_values(|i: int| s[i]);
    assert forall |i: int| 0 <= i < sampled.len() implies
        reader::wf(#[trigger] sampled[i]) && reader::excludes(sampled[i],excluded)
        && reader::no_uninit_query(sampled[i],key) by {
        assert(sampled[i] == s[indices[i]]);
    }
    assert forall |i: int| 0 <= i < sampled.len()-1 implies
        (#[trigger] sampled[i]).direction <= sampled[i+1].direction
        && (sampled[i].direction == sampled[i+1].direction ==>
            writer_transition(sampled[i],sampled[i+1],sampled[i].direction,excluded)) by {
        assert(sampled[i] == s[indices[i]] && sampled[i+1] == s[indices[i+1]]);
        writer_interval(s,indices[i],indices[i+1],excluded);
    }
}

/// A slot in the occupied prefix is live when its predecessor does not mask it.
pub open spec fn live_slot(s: Image, count: int, i: int) -> bool {
    0 <= i < count && s.ptrs[i] != s.ptrs[i+1]
}

/// The occupied prefix and surviving bindings move in the writer's direction.
pub open spec fn insertion_motion(a: Image, b: Image, na: int, nb: int) -> bool {
    &&& durability::active(a,na) && durability::active(b,nb)
    &&& a.keys.len() == b.keys.len() && a.ptrs[0] == b.ptrs[0]
    &&& na <= nb
    &&& (na < nb ==> a.keys[na] == u64::MAX)
    &&& forall |i: int| live_slot(a,na,i) ==> exists |j: int|
        i <= j && live_slot(b,nb,j) && b.keys[j] == a.keys[i]
        && b.ptrs[j+1] == a.ptrs[i+1]
}

/// Unused slots at a stable endpoint use the maximum key, including padding.
pub open spec fn padding_keys(s: Image, count: int) -> bool {
    forall |i: int| count <= i < s.keys.len() ==> #[trigger] s.keys[i] == u64::MAX
}

/// Every physical NULL value is paired with the maximum key.
pub open spec fn null_keys(s: Image) -> bool {
    forall |i: int| 0 <= i < s.keys.len() && #[trigger] s.ptrs[i+1] == 0
        ==> s.keys[i] == u64::MAX
}

pub open spec fn null_key_store(e: durability::Store) -> bool {
    if e.key {
        e.value == u64::MAX || e.before.ptrs[e.index+1] != 0
    } else {
        e.value != 0 || e.before.keys[e.index] == u64::MAX
    }
}

pub proof fn preserve_null_keys(e: durability::Store)
    requires durability::event_valid(e), null_key_store(e), null_keys(e.before),
    ensures null_keys(e.after),
{
    assert forall |i: int| 0 <= i < e.after.keys.len()
        && #[trigger] e.after.ptrs[i+1] == 0 implies e.after.keys[i] == u64::MAX by {
        if i != e.index {
            assert(e.after.ptrs[i+1] == e.before.ptrs[i+1]);
            assert(e.after.keys[i] == e.before.keys[i]);
        }
    }
}

pub open spec fn store_motion(e: durability::Store, insert: bool, introduced: int) -> bool {
    &&& null_key_store(e)
    &&& exists |na: int, nb: int|
        active_key_sources(e.before,e.after,na,nb,introduced) && (if insert {
            insertion_motion(e.before,e.after,na,nb) && order_step(e.before,e.after,na,nb)
        } else {
            insertion_motion(e.after,e.before,nb,na) && order_step(e.after,e.before,nb,na)
        })
}

pub closed spec fn history_motion(h: Seq<durability::Store>, start: int, insert: bool, introduced: int) -> bool {
    0 <= start && forall |i: int| start <= i < h.len() ==> store_motion(#[trigger] h[i],insert,introduced)
}

pub proof fn empty_motion(h: Seq<durability::Store>, insert: bool, introduced: int)
    ensures history_motion(h,h.len() as int,insert,introduced),
{ }

pub proof fn append_motion(h: Seq<durability::Store>, start: int, e: durability::Store, insert: bool, introduced: int)
    requires history_motion(h,start,insert,introduced), store_motion(e,insert,introduced),
    ensures history_motion(h.push(e),start,insert,introduced),
{
    assert forall |i: int| start <= i < h.push(e).len() implies store_motion(#[trigger] h.push(e)[i],insert,introduced) by {
        if i < h.len() { assert(h.push(e)[i] == h[i]); }
    }
}

pub proof fn join_motion(h: Seq<durability::Store>, h1: Seq<durability::Store>, start: int, insert: bool, introduced: int)
    requires h1.take(h.len() as int) == h, h.len() <= h1.len(),
        history_motion(h,start,insert,introduced), history_motion(h1,h.len() as int,insert,introduced),
    ensures history_motion(h1,start,insert,introduced),
{
    assert forall |i: int| start <= i < h1.len() implies store_motion(#[trigger] h1[i],insert,introduced) by {
        if i < h.len() { assert(h1[i] == h[i]); }
    }
}

// In insertion order, the exceptional source moves one cell right. Every
// other live slot keeps its binding. Deletion proves this in reverse order.
pub proof fn record_motion(
    h: Seq<durability::Store>, start: int, e: durability::Store, a: Image, b: Image,
    insert: bool, introduced: int, na: int, nb: int, source: int,
)
    requires history_motion(h,start,insert,introduced), null_key_store(e),
        a == (if insert { e.before } else { e.after }),
        b == (if insert { e.after } else { e.before }),
        order_step(a,b,na,nb),
        (if insert { active_key_sources(a,b,na,nb,introduced) }
            else { active_key_sources(b,a,nb,na,introduced) }),
        durability::active(a,na), durability::active(b,nb), na <= nb,
        na < nb ==> a.keys[na] == u64::MAX,
        a.keys.len() == b.keys.len(), a.ptrs[0] == b.ptrs[0],
        (forall |i: int| live_slot(a,na,i) && i != source ==>
            live_slot(b,nb,i) && b.keys[i] == a.keys[i] && b.ptrs[i+1] == a.ptrs[i+1]),
        (live_slot(a,na,source) ==> live_slot(b,nb,source+1)
            && b.keys[source+1] == a.keys[source] && b.ptrs[source+2] == a.ptrs[source+1]),
    ensures history_motion(h.push(e),start,insert,introduced),
{
    assert forall |i: int| live_slot(a,na,i) implies exists |j: int|
        i <= j && live_slot(b,nb,j) && b.keys[j] == a.keys[i]
        && b.ptrs[j+1] == a.ptrs[i+1] by {
        let j = if i == source { i+1 } else { i };
        assert(i <= j && live_slot(b,nb,j) && b.keys[j] == a.keys[i]
            && b.ptrs[j+1] == a.ptrs[i+1]);
    }
    assert(insertion_motion(a,b,na,nb));
    let before_count = if insert { na } else { nb };
    let after_count = if insert { nb } else { na };
    assert(store_motion(e,insert,introduced)) by {
        assert(active_key_sources(e.before,e.after,before_count,after_count,introduced));
        assert(if insert { insertion_motion(e.before,e.after,before_count,after_count)
            && order_step(e.before,e.after,before_count,after_count) }
            else { insertion_motion(e.after,e.before,after_count,before_count)
                && order_step(e.after,e.before,after_count,before_count) });
    }
    append_motion(h,start,e,insert,introduced);
}

pub open spec fn active_width(s: Image, count: int) -> int {
    if count > 0 && s.ptrs[count-1] == s.ptrs[count] { count-1 } else { count }
}

pub open spec fn ordered_prefix(s: Image, width: int) -> bool {
    forall |i: int,j: int| 0 <= i < j < width ==> #[trigger] s.keys[i] <= #[trigger] s.keys[j]
}

pub open spec fn order_step(a: Image, b: Image, na: int, nb: int) -> bool {
    &&& ordered_prefix(a,active_width(a,na))
    &&& ordered_prefix(b,active_width(b,nb))
    &&& forall |i: int| 0 <= i < active_width(a,na) && i < active_width(b,nb) ==>
        #[trigger] a.keys[i] >= #[trigger] b.keys[i]
}

pub proof fn ordered_update(s: Image, i: int, value: int, width: int)
    requires 0 <= width <= s.keys.len(), 0 <= i < s.keys.len(), ordered_prefix(s,width),
        0 < i < width ==> s.keys[i-1] <= value,
        i+1 < width ==> value <= s.keys[i+1],
    ensures ordered_prefix(durability::set_key(s,i,value),width),
{
    let next = durability::set_key(s,i,value);
    assert forall |a: int,b: int| 0 <= a < b < width implies
        #[trigger] next.keys[a] <= #[trigger] next.keys[b] by {
        if a == i && b > i+1 { assert(s.keys[i+1] <= s.keys[b]); }
        if b == i && a < i-1 { assert(s.keys[a] <= s.keys[i-1]); }
    }
}

pub proof fn ordered_extend(s: Image, width: int)
    requires 0 < width < s.keys.len(), ordered_prefix(s,width),
        s.keys[width-1] <= s.keys[width],
    ensures ordered_prefix(s,width+1),
{
    assert forall |a: int,b: int| 0 <= a < b < width+1 implies
        #[trigger] s.keys[a] <= #[trigger] s.keys[b] by {
        if b == width && a < width-1 { assert(s.keys[a] <= s.keys[width-1]); }
    }
}

pub proof fn gap_width(s: Image, count: int, gap: int)
    requires 0 <= gap < count, unique_gap(s.ptrs,gap,count),
        s.ptrs[gap] == s.ptrs[gap+1],
    ensures active_width(s,count) == (if gap == count-1 { count-1 } else { count }),
{
    if gap < count-1 { assert(s.ptrs[count-1] != s.ptrs[count]); }
}

pub proof fn ordered_copy(a: Image, b: Image, na: int, nb: int)
    requires a.keys == b.keys, nb <= na, ordered_prefix(a,na),
    ensures ordered_prefix(b,nb),
{
    assert forall |i: int,j: int| 0 <= i < j < nb implies
        #[trigger] b.keys[i] <= #[trigger] b.keys[j] by {
        assert(a.keys[i] <= a.keys[j]);
    }
}

pub proof fn normalized_order(s: Image, model: Seq<(int,int)>, count: int)
    requires sorted(model), model.len() == count,
        forall |i: int| 0 <= i < count ==> #[trigger] model[i].0 == s.keys[i],
    ensures ordered_prefix(s,count),
{
    assert forall |i: int,j: int| 0 <= i < j < count implies
        #[trigger] s.keys[i] <= #[trigger] s.keys[j] by {
        assert(model[i].0 < model[j].0);
    }
}

/// Word loads observe the concrete key words and the occupied pointer prefix.
/// A NULL sentinel ends that prefix; padding after it is irrelevant to bindings.
pub open spec fn reader_prefix<const N: usize, const P: usize>(
    n: reader::Node<N,P>, s: Image, count: int, epoch: u64,
) -> bool {
    &&& N as int == s.keys.len() && P as int == N as int+1
    &&& n.direction == epoch
    &&& forall |i: int| 0 <= i < N ==> #[trigger] n.keys[i] == s.keys[i]
    &&& forall |i: int| 0 <= i <= count ==> #[trigger] n.ptrs[i] == s.ptrs[i]
    &&& forall |i: int| count < i < P ==> #[trigger] n.ptrs[i] == 0
}

pub proof fn reader_prefix_slots<const N: usize, const P: usize>(
    n: reader::Node<N,P>, s: Image, count: int, epoch: u64,
)
    requires reader_prefix(n,s,count,epoch), durability::active(s,count),
    ensures
        forall |i: int| 0 <= i < N ==> reader::live(n,i) == live_slot(s,count,i),
        forall |i: int| 0 <= i < N ==> reader::active(n,i) == (i < active_width(s,count)),
{
    assert forall |i: int| 0 <= i < N implies reader::live(n,i) == live_slot(s,count,i)
        && reader::active(n,i) == (i < active_width(s,count)) by {
        if i+1 <= count {
            assert(n.ptrs[i] == s.ptrs[i] && n.ptrs[i+1] == s.ptrs[i+1]);
            if i+2 <= count { assert(n.ptrs[i+2] != 0); }
            else if i+2 < P { assert(n.ptrs[i+2] == 0); }
        } else {
            assert(n.ptrs[i+1] == 0);
        }
    }
}

proof fn live_binding_in_view(s: Image, count: int, i: int)
    requires durability::active(s,count), live_slot(s,count,i),
    ensures durability::observe(s).contains((s.keys[i],s.ptrs[i+1])),
    decreases count,
{
    reveal(durability::view);
    if i > 0 {
        let tail = Image { keys: s.keys.drop_first(), ptrs: s.ptrs.drop_first() };
        assert forall |j: int| 0 <= j < count implies #[trigger] tail.ptrs[j] != 0 by {
            assert(tail.ptrs[j] == s.ptrs[j+1]);
        }
        live_binding_in_view(tail,count-1,i-1);
        let j = choose |j: int| 0 <= j < durability::observe(tail).len()
            && durability::observe(tail)[j] == (tail.keys[i-1],tail.ptrs[i]);
        let rank = if s.ptrs[0] == s.ptrs[1] { j } else { j+1 };
        assert(durability::observe(s)[rank] == (s.keys[i],s.ptrs[i+1]));
        assert(durability::observe(s).contains(durability::observe(s)[rank]));
    } else {
        assert(durability::observe(s)[0] == (s.keys[0],s.ptrs[1]));
        assert(durability::observe(s).contains(durability::observe(s)[0]));
    }
}

proof fn live_keys_ordered(s: Image, count: int, i: int, j: int)
    requires durability::active(s,count), sorted(durability::observe(s)),
        0 <= i < j < count, live_slot(s,count,i), live_slot(s,count,j),
    ensures s.keys[i] < s.keys[j],
    decreases count,
{
    reveal(durability::view);
    let tail = Image { keys: s.keys.drop_first(), ptrs: s.ptrs.drop_first() };
    assert forall |k: int| 0 <= k < count implies #[trigger] tail.ptrs[k] != 0 by {
        assert(tail.ptrs[k] == s.ptrs[k+1]);
    }
    if i == 0 {
        live_binding_in_view(tail,count-1,j-1);
        let k = choose |k: int| 0 <= k < durability::observe(tail).len()
            && durability::observe(tail)[k] == (tail.keys[j-1],tail.ptrs[j]);
        assert(durability::observe(s)[0].0 == s.keys[0]);
        assert(durability::observe(s)[k+1].0 == s.keys[j]);
        assert(durability::observe(s)[0].0 < durability::observe(s)[k+1].0);
    } else {
        assert forall |a: int,b: int| 0 <= a < b < durability::observe(tail).len()
            implies #[trigger] durability::observe(tail)[a].0 < #[trigger] durability::observe(tail)[b].0 by {
            let offset: int = if s.ptrs[0] == s.ptrs[1] { 0 } else { 1 };
            assert(durability::observe(tail)[a] == durability::observe(s)[a+offset]);
            assert(durability::observe(tail)[b] == durability::observe(s)[b+offset]);
            assert(durability::observe(s)[a+offset].0 < durability::observe(s)[b+offset].0);
        }
        live_keys_ordered(tail,count-1,i-1,j-1);
    }
}

pub proof fn reader_prefix_wf<const N: usize, const P: usize>(
    n: reader::Node<N,P>, s: Image, count: int, epoch: u64,
)
    requires reader_prefix(n,s,count,epoch), durability::active(s,count),
        durability::physical_shape(s), sorted(durability::observe(s)),
        ordered_prefix(s,active_width(s,count)),
    ensures reader::wf(n),
{
    reader_prefix_slots(n,s,count,epoch);
    let width = choose |width: int| durability::active(s,width) && (
        (forall |i: int,j: int| 0 <= i < j <= width ==> #[trigger] s.ptrs[i] != #[trigger] s.ptrs[j])
        || exists |g: int| 0 <= g < width && s.ptrs[g] == s.ptrs[g+1] && unique_gap(s.ptrs,g,width));
    if count != width {
        let first = if count < width { count } else { width };
        assert(s.ptrs[first+1] == 0 && s.ptrs[first+1] != 0);
    }
    let unique = forall |i: int,j: int| 0 <= i < j <= count
        ==> #[trigger] s.ptrs[i] != #[trigger] s.ptrs[j];
    let gap = if unique { -1 } else {
        choose |g: int| 0 <= g < count && s.ptrs[g] == s.ptrs[g+1] && unique_gap(s.ptrs,g,count)
    };
    assert forall |i: int,j: int| 0 <= i < j < P && n.ptrs[i] == 0 implies n.ptrs[j] == 0 by {
        if i <= count { assert(n.ptrs[i] == s.ptrs[i] && s.ptrs[i] != 0); }
    }
    assert forall |i: int,j: int| 0 <= i < j < N && reader::active(n,i) && reader::active(n,j)
        implies n.keys[i] <= n.keys[j] by {
        assert(s.keys[i] <= s.keys[j]);
        assert(n.keys[i] == s.keys[i] && n.keys[j] == s.keys[j]);
    }
    assert forall |i: int,j: int| 0 <= i < j < N && #[trigger] n.ptrs[i+1] != 0 && #[trigger] n.ptrs[j+1] != 0
        implies n.ptrs[i] != n.ptrs[i+1] || n.ptrs[j] != n.ptrs[j+1] by {
        assert(j+1 <= count);
        assert(n.ptrs[i] == s.ptrs[i] && n.ptrs[i+1] == s.ptrs[i+1]);
        assert(n.ptrs[j] == s.ptrs[j] && n.ptrs[j+1] == s.ptrs[j+1]);
        if !unique && s.ptrs[i] == s.ptrs[i+1] { assert(i == gap); }
        if !unique && s.ptrs[j] == s.ptrs[j+1] { assert(j == gap); }
    }
    assert forall |i: int,j: int| 0 <= i < j < N && reader::live(n,i) && reader::live(n,j)
        implies n.keys[i] != n.keys[j] && n.ptrs[i+1] != n.ptrs[j+1] by {
        live_keys_ordered(s,count,i,j);
        assert(n.keys[i] == s.keys[i] && n.keys[j] == s.keys[j]);
        assert(n.ptrs[i+1] == s.ptrs[i+1] && n.ptrs[j+1] == s.ptrs[j+1]);
        if !unique && s.ptrs[i+1] == s.ptrs[j+1] { assert(j == gap); }
    }
}

pub proof fn reader_store_transition<const N: usize, const P: usize>(
    a: reader::Node<N,P>, b: reader::Node<N,P>, sa: Image, sb: Image,
    na: int, nb: int, epoch: u64, excluded: u64,
)
    requires reader_prefix(a,sa,na,epoch), reader_prefix(b,sb,nb,epoch),
        insertion_motion(sa,sb,na,nb), order_step(sa,sb,na,nb),
        durability::physical_shape(sa), durability::physical_shape(sb),
        sorted(durability::observe(sa)), sorted(durability::observe(sb)),
        reader::excludes(a,excluded), reader::excludes(b,excluded),
    ensures reader::transition(a,b,excluded),
{
    reader_prefix_slots(a,sa,na,epoch);
    reader_prefix_slots(b,sb,nb,epoch);
    reader_prefix_wf(a,sa,na,epoch);
    reader_prefix_wf(b,sb,nb,epoch);
    assert forall |i: int| 0 <= i < P && a.ptrs[i] != 0 implies b.ptrs[i] != 0 by {
        assert(i <= na <= nb);
        assert(b.ptrs[i] == sb.ptrs[i]);
    }
    assert forall |i: int| reader::live(a,i) implies exists |j: int|
        i <= j < N && reader::live(b,j) && b.keys[j] == a.keys[i] && b.ptrs[j+1] == a.ptrs[i+1] by {
        assert(live_slot(sa,na,i));
        let j = choose |j: int| i <= j && live_slot(sb,nb,j)
            && sb.keys[j] == sa.keys[i] && sb.ptrs[j+1] == sa.ptrs[i+1];
        assert(reader::live(b,j));
        assert(a.keys[i] == sa.keys[i] && b.keys[j] == sb.keys[j]);
        assert(b.ptrs[j+1] == sb.ptrs[j+1] && a.ptrs[i+1] == sa.ptrs[i+1]);
    }
    assert forall |i: int| reader::active(a,i) && reader::active(b,i) implies a.keys[i] >= b.keys[i] by {
        assert(a.keys[i] == sa.keys[i] && b.keys[i] == sb.keys[i]);
        assert(sa.keys[i] >= sb.keys[i]);
    }
}

pub proof fn publication_order(s: Image, limit: int, pos: int, key: int, value: int,
    target: Seq<(int,int)>)
    requires 0 <= pos < limit < s.keys.len(),
        s.ptrs.len() == s.keys.len()+1, sorted(target),
        unique_gap(s.ptrs,pos,limit),
        forall |i: int| 0 <= i <= limit ==> #[trigger] s.ptrs[i] != value,
        shift::visible(s.keys.take(limit).update(pos,key),
            s.ptrs.take(limit+1).update(pos+1,value)) == target,
    ensures ordered_prefix(durability::set_key(s,pos,key),limit),
        pos+1 < limit ==> key < s.keys[pos+1],
{
    let keys = s.keys.take(limit).update(pos,key);
    let p = s.ptrs.take(limit+1);
    let ptrs = p.update(pos+1,value);
    assert forall |i: int,j: int| 0 <= i < j <= limit && #[trigger] p[i] == #[trigger] p[j]
        implies i == pos && j == pos+1 by {
        assert(p[i] == s.ptrs[i] && p[j] == s.ptrs[j]);
    }
    assert forall |i: int| 0 <= i <= limit implies p[i] != value by {
        assert(p[i] == s.ptrs[i]);
    }
    publish_unique(p,pos,limit,value);
    assert forall |i: int| 0 <= i < limit implies #[trigger] ptrs[i] != ptrs[i+1] by { }
    unmasked_length(keys,ptrs);
    assert forall |i: int,j: int| 0 <= i < j < limit implies
        #[trigger] durability::set_key(s,pos,key).keys[i] <= #[trigger] durability::set_key(s,pos,key).keys[j] by {
        assert(target[i].0 < target[j].0);
        assert(target[i] == (keys[i],ptrs[i+1]) && target[j] == (keys[j],ptrs[j+1]));
    }
    if pos+1 < limit {
        assert(target[pos].0 < target[pos+1].0);
        assert(target[pos].0 == key && target[pos+1].0 == s.keys[pos+1]);
    }
}

/// Interpret an actual logged word store as a callback transition when the
/// observations satisfy the reader's fixed excluded-key condition.
pub proof fn history_reader_transition<const N: usize, const P: usize>(
    h: Seq<durability::Store>, start: int, i: int,
    old: Seq<(int,int)>, new: Seq<(int,int)>,
    a: reader::Node<N,P>, b: reader::Node<N,P>, na: int, nb: int, epoch: u64, excluded: u64, introduced: int,
)
    requires start <= i < h.len(),
        history_motion(h,start,epoch % 2 == 0,introduced),
        durability::old_or_new(h,start,old,new), sorted(old), sorted(new),
        reader_prefix(a,h[i].before,na,epoch), reader_prefix(b,h[i].after,nb,epoch),
        durability::active(h[i].before,na), durability::active(h[i].after,nb),
        reader::excludes(a,excluded), introduced != excluded,
    ensures writer_transition(a,b,epoch,excluded),
{
    let e = h[i];
    let insert = epoch % 2 == 0;
    assert(store_motion(e,insert,introduced));
    let (ca, cb) = choose |ca: int, cb: int| if insert {
        insertion_motion(e.before,e.after,ca,cb) && order_step(e.before,e.after,ca,cb)
            && active_key_sources(e.before,e.after,ca,cb,introduced)
    } else {
        insertion_motion(e.after,e.before,cb,ca) && order_step(e.after,e.before,cb,ca)
            && active_key_sources(e.before,e.after,ca,cb,introduced)
    };
    same_occupied_count(e.before,na,ca);
    same_occupied_count(e.after,nb,cb);
    assert(sorted(durability::observe(e.before)) && sorted(durability::observe(e.after)));
    reader_prefix_slots(a,e.before,na,epoch);
    reader_prefix_slots(b,e.after,nb,epoch);
    assert forall |j: int| reader::active(b,j) implies b.keys[j] != excluded by {
        assert(e.after.keys[j] == b.keys[j] && j < active_width(e.after,nb));
        if b.keys[j] == excluded {
            let source = choose |k: int| 0 <= k < active_width(e.before,na)
                && e.before.keys[k] == e.after.keys[j];
            assert(reader::active(a,source));
            assert(a.keys[source] == e.before.keys[source]);
        }
    }
    if insert {
        reader_store_transition(a,b,e.before,e.after,na,nb,epoch,excluded);
    } else {
        reader_store_transition(b,a,e.after,e.before,nb,na,epoch,excluded);
    }
}

pub proof fn same_occupied_count(s: Image, a: int, b: int)
    requires durability::active(s,a), durability::active(s,b),
    ensures a == b,
{
    if a < b { assert(s.ptrs[a+1] == 0 && s.ptrs[a+1] != 0); }
    if b < a { assert(s.ptrs[b+1] == 0 && s.ptrs[b+1] != 0); }
}

pub closed spec fn active_key_sources(a: Image, b: Image, na: int, nb: int, introduced: int) -> bool {
    forall |i: int| 0 <= i < active_width(b,nb) ==> (#[trigger] b.keys[i] == introduced)
        || (exists |j: int| 0 <= j < active_width(a,na) && a.keys[j] == b.keys[i])
}

pub proof fn key_sources_except(a: Image, b: Image, na: int, nb: int, introduced: int, at: int, source: int)
    requires durability::active(a,na), durability::active(b,nb),
        forall |i: int| 0 <= i < active_width(b,nb) && i != at ==>
            i < active_width(a,na) && #[trigger] b.keys[i] == a.keys[i],
        0 <= at < active_width(b,nb) ==> (b.keys[at] == introduced)
            || (0 <= source < active_width(a,na) && a.keys[source] == b.keys[at]),
    ensures active_key_sources(a,b,na,nb,introduced),
{
    reveal(active_key_sources);
    assert forall |i: int| 0 <= i < active_width(b,nb) implies
        (#[trigger] b.keys[i] == introduced)
        || (exists |j: int| 0 <= j < active_width(a,na) && a.keys[j] == b.keys[i]) by {
        if b.keys[i] != introduced {
            if i != at {
                assert(a.keys[i] == b.keys[i]);
                assert(i < active_width(a,na));
                assert(exists |j: int| 0 <= j < active_width(a,na) && a.keys[j] == b.keys[i]);
            } else {
                assert(0 <= source < active_width(a,na) && a.keys[source] == b.keys[i]);
            }
        }
    }
}

pub open spec fn word_observations<const N: usize, const P: usize>(
    h: Seq<durability::Store>, start: int, views: Seq<reader::Node<N,P>>,
    counts: Seq<int>, epoch: u64,
) -> bool {
    &&& 0 <= start <= h.len()
    &&& views.len() == h.len()-start+1 && counts.len() == views.len()
    &&& forall |i: int| 0 <= i < views.len()-1 ==> {
        let e = #[trigger] h[start+i];
        &&& reader_prefix(views[i],e.before,counts[i],epoch)
        &&& reader_prefix(views[i+1],e.after,counts[i+1],epoch)
        &&& durability::active(e.before,counts[i])
        &&& durability::active(e.after,counts[i+1])
    }
}

proof fn certify_word_prefix<const N: usize, const P: usize>(
    h: Seq<durability::Store>, start: int, views: Seq<reader::Node<N,P>>, counts: Seq<int>,
    old: Seq<(int,int)>, new: Seq<(int,int)>, epoch: u64, excluded: u64, introduced: int,
    end: int,
)
    requires word_observations(h,start,views,counts,epoch), 0 <= end < views.len(),
        history_motion(h,start,epoch % 2 == 0,introduced), introduced != excluded,
        durability::old_or_new(h,start,old,new), sorted(old), sorted(new),
        reader::excludes(views[0],excluded),
    ensures reader::excludes(views[end],excluded),
        forall |i: int| 0 <= i < end ==>
            writer_transition(#[trigger] views[i],views[i+1],epoch,excluded),
    decreases end,
{
    if end > 0 {
        certify_word_prefix(h,start,views,counts,old,new,epoch,excluded,introduced,end-1);
        let prev = end-1;
        let index = start+prev;
        assert(durability::active(h[index].before,counts[prev]));
        history_reader_transition(h,start,index,old,new,views[prev],views[end],
            counts[prev],counts[end],epoch,excluded,introduced);
        assert forall |i: int| 0 <= i < end implies
            writer_transition(#[trigger] views[i],views[i+1],epoch,excluded) by {
            if i < prev { assert(writer_transition(views[i],views[i+1],epoch,excluded)); }
        }
    }
}

/// Project one concrete insertion or deletion into writer events. The first
/// edge is the publication of the operation's epoch, or a stutter. The rest
/// are exactly the record stores certified by the writer.
pub proof fn certify_operation<const N: usize, const P: usize>(
    h0: Seq<durability::Store>, h: Seq<durability::Store>,
    before: Image, after: Image, old: Seq<(int,int)>, new: Seq<(int,int)>,
    initial: reader::Node<N,P>, views: Seq<reader::Node<N,P>>, counts: Seq<int>,
    epoch: u64, insert: bool, done: bool, excluded: u64, introduced: int,
)
    requires operation_epoch(initial.direction,epoch,insert,done),
        done ==> insert == (epoch % 2 == 0),
        !done ==> h == h0,
        durability::extends(h0,before,h,after),
        history_motion(h,h0.len() as int,insert,introduced),
        durability::old_or_new(h,h0.len() as int,old,new),
        sorted(old), sorted(new), introduced != excluded,
        word_observations(h,h0.len() as int,views,counts,epoch),
        reader_prefix(initial,before,counts[0],initial.direction),
        reader_prefix(views[0],before,counts[0],epoch),
        reader_prefix(views.last(),after,counts.last(),epoch),
        durability::active(before,counts[0]), durability::physical_shape(before),
        sorted(durability::observe(before)), ordered_prefix(before,active_width(before,counts[0])),
        reader::wf(initial), reader::excludes(initial,excluded),
    ensures ({
        let events = seq![initial] + views;
        &&& reader::excludes(views.last(),excluded)
        &&& forall |i: int| 0 <= i < events.len()-1 ==>
            writer_event(#[trigger] events[i],events[i+1],excluded)
    }),
{
    let first = views[0];
    assert forall |i: int| 0 <= i < N implies initial.keys[i] == first.keys[i] by {
        assert(initial.keys[i] == before.keys[i] && first.keys[i] == before.keys[i]);
    }
    assert forall |i: int| 0 <= i < P implies initial.ptrs[i] == first.ptrs[i] by {
        if i <= counts[0] { assert(initial.ptrs[i] == before.ptrs[i] && first.ptrs[i] == before.ptrs[i]); }
    }
    assert(initial.keys@ =~= first.keys@ && initial.ptrs@ =~= first.ptrs@);
    reader_prefix_wf(first,before,counts[0],epoch);
    reader_prefix_slots(first,before,counts[0],epoch);
    reader_prefix_slots(initial,before,counts[0],initial.direction);
    assert forall |i: int| reader::active(first,i) implies first.keys[i] != excluded by {
        assert(reader::active(initial,i) && first.keys[i] == initial.keys[i]);
    }
    if initial.direction == epoch {
        assert forall |i: int| reader::live(initial,i) implies exists |j: int| i <= j < N
            && reader::live(first,j) && first.keys[j] == initial.keys[i]
            && first.ptrs[j+1] == initial.ptrs[i+1] by { assert(reader::live(first,i)); }
        assert forall |i: int| reader::live(first,i) implies exists |j: int| i <= j < N
            && reader::live(initial,j) && initial.keys[j] == first.keys[i]
            && initial.ptrs[j+1] == first.ptrs[i+1] by { assert(reader::live(initial,i)); }
        assert(writer_transition(initial,first,epoch,excluded));
    }
    assert(writer_event(initial,first,excluded));
    if done {
        certify_word_prefix(h,h0.len() as int,views,counts,old,new,epoch,excluded,introduced,views.len()-1);
    }
    let events = seq![initial] + views;
    assert forall |i: int| 0 <= i < events.len()-1 implies
        writer_event(#[trigger] events[i],events[i+1],excluded) by {
        if i == 0 {
            assert(events[0] == initial && events[1] == first);
        } else {
            assert(done);
            assert(events[i] == views[i-1] && events[i+1] == views[i]);
            assert(writer_transition(views[i-1],views[i],epoch,excluded));
        }
    }
}

pub proof fn key_store_sources(a: Image, b: Image, count: int, introduced: int, at: int, source: int)
    requires durability::active(a,count), durability::active(b,count),
        a.ptrs == b.ptrs, 0 <= at < a.keys.len(),
        b.keys == a.keys.update(at,b.keys[at]),
        at < active_width(b,count) ==> (b.keys[at] == introduced)
            || (0 <= source < active_width(a,count) && a.keys[source] == b.keys[at]),
    ensures active_key_sources(a,b,count,count,introduced),
{
    assert forall |i: int| 0 <= i < active_width(b,count) && i != at implies
        i < active_width(a,count) && #[trigger] b.keys[i] == a.keys[i] by {
        assert(b.keys[i] == a.keys.update(at,b.keys[at])[i]);
    }
    key_sources_except(a,b,count,count,introduced,at,source);
}

pub proof fn pointer_store_sources(a: Image, b: Image, na: int, nb: int, introduced: int, source: int)
    requires durability::active(a,na), durability::active(b,nb), a.keys == b.keys,
        active_width(b,nb) <= active_width(a,na)+1,
        active_width(b,nb) > active_width(a,na) ==> {
            let at = active_width(a,na);
            (b.keys[at] == introduced) || (0 <= source < at && a.keys[source] == b.keys[at])
        },
    ensures active_key_sources(a,b,na,nb,introduced),
{
    let at = active_width(a,na);
    assert forall |i: int| 0 <= i < active_width(b,nb) && i != at implies
        i < active_width(a,na) && #[trigger] b.keys[i] == a.keys[i] by { }
    key_sources_except(a,b,na,nb,introduced,at,source);
}
}
