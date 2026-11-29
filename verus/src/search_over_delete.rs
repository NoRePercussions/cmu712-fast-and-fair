//! Backward search over deletion callbacks, with an explicit stale-key exception.
use vstd::prelude::*;
#[path = "search_over_insert_no_aba_generic.rs"]
pub mod insert;
pub use insert::Node;
#[cfg(verus_keep_ghost)]
use insert::{wf, active, live, binding, binding_unique};
verus! {
// Deletion's endpoint order is exactly the reverse of insertion's order:
// survivors come from an old cell to their right; NULL occupancy only grows;
// active keys increase; headers remain fixed; no new logical bindings.
pub open spec fn progress<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>) -> bool {
    insert::progress(b,a)
}
pub open spec fn transition<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, excluded: u64) -> bool {
    insert::transition(b,a,excluded)
}
pub proof fn transition_reflexive<const N: usize, const P: usize>(a: Node<N,P>, excluded: u64)
    requires wf(a), insert::excludes(a,excluded), ensures transition(a,a,excluded),
{ insert::transition_reflexive(a,excluded); }
pub proof fn transition_transitive<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, c: Node<N,P>, excluded: u64)
    requires transition(a,b,excluded), transition(b,c,excluded), ensures transition(a,c,excluded),
{ insert::transition_transitive(c,b,a,excluded); }
pub proof fn active_retreats<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, i: int)
    requires wf(a), progress(a,b), active(b,i), ensures active(a,i),
{ insert::active_persists(b,a,i); }
pub closed spec fn trace_ok<const N: usize, const P: usize>(s: Seq<Node<N,P>>, excluded: u64) -> bool {
    s.len() > 1 && forall |t: int| 0 <= t < s.len()-1 ==>
        transition(#[trigger] s[t],s[t+1],excluded)
}
pub proof fn certify_trace<const N: usize, const P: usize>(s: Seq<Node<N,P>>, excluded: u64)
    requires s.len() > 1, forall |t: int| 0 <= t < s.len()-1 ==>
        transition(#[trigger] s[t],s[t+1],excluded),
    ensures trace_ok(s,excluded),
{ reveal(trace_ok); }
pub proof fn trace_state_valid<const N: usize, const P: usize>(s: Seq<Node<N,P>>, t: int, excluded: u64)
    requires trace_ok(s,excluded), 0 <= t < s.len(), ensures wf(s[t]), insert::excludes(s[t],excluded),
{
    reveal(trace_ok);
    if t < s.len()-1 { assert(transition(s[t],s[t+1],excluded)); }
    else { assert(transition(s[t-1],s[t],excluded)); }
}
pub proof fn interval<const N: usize, const P: usize>(s: Seq<Node<N,P>>, a: int, b: int, excluded: u64)
    requires trace_ok(s,excluded), 0 <= a <= b < s.len(), ensures transition(s[a],s[b],excluded),
    decreases b-a,
{
    reveal(trace_ok);
    if a == b { trace_state_valid(s,a,excluded); transition_reflexive(s[a],excluded); }
    else if a+1 < b {
        interval(s,a,b-1,excluded);
        transition_transitive(s[a],s[b-1],s[b],excluded);
    }
}
// limit is exclusive; scan right-to-left without an early NULL stop.
// The load order is the repository's backward reader: key, left, right, key.
pub open spec fn eval<const N: usize, const P: usize>(s: Seq<Node<N,P>>, t: int, limit: int, key: u64) -> (u64,int)
    recommends 0 <= limit <= N, 0 <= t, t+4*limit < s.len(), decreases limit,
{
    if limit <= 0 { (0,t) }
    else if s[t].keys[limit-1] != key { eval(s,t+1,limit-1,key) }
    else if s[t+2].ptrs[limit] != 0 && s[t+2].ptrs[limit] != s[t+1].ptrs[limit-1]
        && s[t+3].keys[limit-1] == key { (s[t+2].ptrs[limit],t+4) }
    else { eval(s,t+4,limit-1,key) }
}
pub open spec fn clean_trace<const N: usize, const P: usize>(s: Seq<Node<N,P>>, key: u64) -> bool {
    insert::clean_trace(s,key)
}
// Every currently live query binding lies in the remaining prefix.
pub open spec fn below<const N: usize, const P: usize>(n: Node<N,P>, key: u64, limit: int) -> bool {
    forall |j: int| live(n,j) && n.keys[j] == key ==> j < limit
}
pub proof fn below_progress<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, key: u64, limit: int)
    requires progress(a,b), below(a,key,limit), ensures below(b,key,limit),
{
    assert forall |i: int| live(b,i) && b.keys[i] == key implies i < limit by {
        let j = choose |j: int| i <= j < N && live(a,j)
            && a.keys[j] == b.keys[i] && a.ptrs[j+1] == b.ptrs[i+1];
    }
}
pub proof fn key_between<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, c: Node<N,P>, i: int, excluded: u64)
    requires transition(a,b,excluded), transition(b,c,excluded), active(c,i), a.keys[i] == c.keys[i],
    ensures active(a,i), active(b,i), b.keys[i] == a.keys[i],
{
    insert::key_between(c,b,a,i,excluded);
    active_retreats(a,b,i);
}
// A masked candidate comes from the live predecessor. Its earlier position
// identifies the sampled left pointer unless it already belongs to the query.
pub proof fn accepted_binding<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, c: Node<N,P>, d: Node<N,P>, i: int, key: u64, excluded: u64)
    requires 0 <= i < N, transition(a,b,excluded), transition(b,c,excluded), transition(c,d,excluded),
        insert::no_uninit_query(d,key), a.keys[i] == key, d.keys[i] == key,
        c.ptrs[i+1] != 0, c.ptrs[i+1] != b.ptrs[i],
    ensures binding(a,key,c.ptrs[i+1],0),
{
    transition_transitive(a,b,c,excluded);
    transition_transitive(b,c,d,excluded);
    key_between(a,b,d,i,excluded);
    key_between(a,c,d,i,excluded);
    let value = c.ptrs[i+1];
    if live(c,i) {
        assert(binding(c,key,value,0));
    } else {
        assert(c.ptrs[i] == value);
        assert(i > 0);
        assert(c.ptrs[(i-1)+1] != 0 && c.ptrs[i+1] != 0);
        assert(c.ptrs[i-1] != c.ptrs[i] || c.ptrs[i] != c.ptrs[i+1]);
        assert(live(c,i-1));
        let predecessor = c.keys[i-1];
        assert(active(c,i-1) && active(c,i));
        assert(predecessor <= c.keys[i]);
        assert(predecessor <= key);
        if predecessor < key {
            let j = choose |j: int| i-1 <= j < N && live(b,j)
                && b.keys[j] == predecessor && b.ptrs[j+1] == value;
            if j > i { assert(active(b,j)); assert(key <= b.keys[j]); }
            assert(j != i);
            assert(j == i-1);
            assert(b.ptrs[i] == value);
            assert(false);
        }
        assert(binding(c,key,value,0));
    }
    insert::binding_progress(c,a,key,value,0);
}

pub proof fn skip_different_key<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, i: int, key: u64)
    requires 0 <= i < N, progress(a,b), below(a,key,i+1), a.keys[i] != key,
    ensures below(b,key,i),
{
    assert forall |j: int| live(a,j) && a.keys[j] == key implies j < i by { }
    below_progress(a,b,key,i);
}
pub proof fn skip_rejected<const N: usize, const P: usize>(b: Node<N,P>, c: Node<N,P>, d: Node<N,P>, e: Node<N,P>, i: int, key: u64)
    requires 0 <= i < N, progress(b,c), progress(c,d), progress(d,e), below(b,key,i+1),
        c.ptrs[i+1] == 0 || c.ptrs[i+1] == b.ptrs[i] || d.keys[i] != key,
    ensures below(e,key,i),
{
    below_progress(b,c,key,i+1);
    below_progress(c,d,key,i+1);
    below_progress(d,e,key,i+1);
    insert::progress_transitive(e,d,c);
    insert::progress_transitive(e,c,b);
    assert forall |j: int| live(e,j) && e.keys[j] == key implies j < i by {
        if j == i {
            let v = e.ptrs[i+1];
            let k = choose |k: int| i <= k < N && live(b,k)
                && b.keys[k] == key && b.ptrs[k+1] == v;
            assert(k == i);
            let h = choose |h: int| i <= h < N && live(c,h)
                && c.keys[h] == key && c.ptrs[h+1] == v;
            assert(h == i);
            let g = choose |g: int| i <= g < N && live(d,g)
                && d.keys[g] == key && d.ptrs[g+1] == v;
            assert(g == i);
            assert(c.ptrs[i+1] != 0 && c.ptrs[i+1] != b.ptrs[i] && d.keys[i] == key);
            assert(false);
        }
    }
}
pub proof fn eval_correct<const N: usize, const P: usize>(s: Seq<Node<N,P>>, t: int, limit: int, key: u64, excluded: u64)
    requires trace_ok(s,excluded), clean_trace(s,key), 0 <= limit <= N,
        0 <= t, t+4*limit < s.len(), below(s[t],key,limit),
    ensures t <= eval(s,t,limit,key).1 <= t+4*limit,
        eval(s,t,limit,key).0 != 0 ==> binding(s[t],key,eval(s,t,limit,key).0,0),
        forall |v: u64| binding(s[eval(s,t,limit,key).1],key,v,0) ==> eval(s,t,limit,key).0 == v,
    decreases limit,
{
    trace_state_valid(s,t,excluded);
    if limit == 0 {
        assert forall |v: u64| #[trigger] binding(s[t],key,v,0) implies eval(s,t,limit,key).0 == v by {
            let j = choose |j: int| 0 <= j < N && live(s[t],j)
                && s[t].keys[j] == key && s[t].ptrs[j+1] == v;
            assert(j < 0);
        }
    } else {
        let i = limit-1;
        if s[t].keys[i] != key {
            interval(s,t,t+1,excluded);
            skip_different_key(s[t],s[t+1],i,key);
            eval_correct(s,t+1,i,key,excluded);
            if eval(s,t,limit,key).0 != 0 {
                insert::binding_progress(s[t+1],s[t],key,eval(s,t,limit,key).0,0);
            }
        } else {
            interval(s,t,t+1,excluded);
            interval(s,t+1,t+2,excluded);
            interval(s,t+2,t+3,excluded);
            interval(s,t+3,t+4,excluded);
            below_progress(s[t],s[t+1],key,limit);
            if s[t+2].ptrs[i+1] != 0 && s[t+2].ptrs[i+1] != s[t+1].ptrs[i]
                && s[t+3].keys[i] == key {
                accepted_binding(s[t],s[t+1],s[t+2],s[t+3],i,key,excluded);
                interval(s,t,t+4,excluded);
                assert forall |v: u64| #[trigger] binding(s[t+4],key,v,0) implies eval(s,t,limit,key).0 == v by {
                    insert::binding_progress(s[t+4],s[t],key,v,0);
                    binding_unique(s[t],key,v,s[t+2].ptrs[i+1]);
                }
            } else {
                skip_rejected(s[t+1],s[t+2],s[t+3],s[t+4],i,key);
                eval_correct(s,t+4,i,key,excluded);
                interval(s,t,t+4,excluded);
                if eval(s,t,limit,key).0 != 0 {
                    insert::binding_progress(s[t+4],s[t],key,eval(s,t,limit,key).0,0);
                }
            }
        }
    }
}
}
