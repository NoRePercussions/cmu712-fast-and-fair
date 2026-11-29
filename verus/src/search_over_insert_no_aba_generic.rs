//! Arbitrary-capacity forward search with no uninitialized key equal to the query.
use vstd::prelude::*;
verus! {
pub struct Node<const N: usize, const P: usize> { pub keys: [u64; N], pub ptrs: [u64; P], pub direction: u64 }
pub open spec fn live<const N: usize, const P: usize>(n: Node<N,P>, i: int) -> bool {
    0 <= i < N && n.ptrs[i+1] != 0 && n.ptrs[i] != n.ptrs[i+1]
}
pub open spec fn active<const N: usize, const P: usize>(n: Node<N,P>, i: int) -> bool {
    0 <= i < N && n.ptrs[i+1] != 0
        && (n.ptrs[i] != n.ptrs[i+1] || (i < (N as int) - 1 && n.ptrs[i+2] != 0))
}
pub open spec fn wf<const N: usize, const P: usize>(n: Node<N,P>) -> bool {
    &&& (P as int) == (N as int) + 1
    &&& n.ptrs[0] != 0
    &&& forall |i: int, j: int| 0 <= i < j < P && n.ptrs[i] == 0 ==> n.ptrs[j] == 0
    &&& forall |i: int, j: int| 0 <= i < j < N && active(n,i) && active(n,j)
        ==> n.keys[i] <= n.keys[j]
    &&& forall |i: int, j: int| 0 <= i < j < N && #[trigger] n.ptrs[i+1] != 0 && #[trigger] n.ptrs[j+1] != 0
        ==> n.ptrs[i] != n.ptrs[i+1] || n.ptrs[j] != n.ptrs[j+1]
    &&& forall |i: int, j: int| 0 <= i < j < N && live(n,i) && live(n,j)
        ==> n.keys[i] != n.keys[j] && n.ptrs[i+1] != n.ptrs[j+1]
}
// A partial progress preorder: logical bindings persist at the same or a
// greater index, occupied pointers persist, fixed header words persist.
// No numeric order on pointer identities is imposed.
pub open spec fn progress<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>) -> bool {
    &&& a.ptrs[0] == b.ptrs[0] && a.direction == b.direction
    &&& forall |i: int| 0 <= i < P && a.ptrs[i] != 0 ==> b.ptrs[i] != 0
    &&& forall |i: int| live(a,i) ==> exists |j: int| i <= j < N
        && live(b,j) && b.keys[j] == a.keys[i] && b.ptrs[j+1] == a.ptrs[i+1]
}
pub proof fn progress_reflexive<const N: usize, const P: usize>(a: Node<N,P>) ensures progress(a,a) {
    assert forall |i: int| live(a,i) implies exists |j: int| i <= j < N
        && live(a,j) && a.keys[j] == a.keys[i] && a.ptrs[j+1] == a.ptrs[i+1] by {
        assert(live(a,i));
    }
}
pub proof fn progress_transitive<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, c: Node<N,P>)
    requires progress(a,b), progress(b,c), ensures progress(a,c)
{
    assert forall |i: int| live(a,i) implies exists |k: int| i <= k < N
        && live(c,k) && c.keys[k] == a.keys[i] && c.ptrs[k+1] == a.ptrs[i+1] by {
        let j = choose |j: int| i <= j < N && live(b,j)
            && b.keys[j] == a.keys[i] && b.ptrs[j+1] == a.ptrs[i+1];
        let k = choose |k: int| j <= k < N && live(c,k)
            && c.keys[k] == b.keys[j] && c.ptrs[k+1] == b.ptrs[j+1];
        assert(i <= k < N && live(c,k) && c.keys[k] == a.keys[i]
            && c.ptrs[k+1] == a.ptrs[i+1]);
    }
}
pub open spec fn excludes<const N: usize, const P: usize>(n: Node<N,P>, key: u64) -> bool {
    forall |i: int| active(n,i) ==> n.keys[i] != key
}
pub open spec fn same<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>) -> bool {
    a.keys@ == b.keys@ && a.ptrs@ == b.ptrs@ && a.direction == b.direction
}
pub open spec fn rule6<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>) -> bool {
    forall |i: int| active(a,i) && active(b,i) ==> a.keys[i] >= b.keys[i]
}
pub open spec fn transition<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, excluded: u64) -> bool {
    wf(a) && wf(b) && progress(a,b) && rule6(a,b)
        && excludes(a,excluded) && excludes(b,excluded)
}
// Initialized cells never become uninitialized again under valid progress.
// A live binding that leaves a cell must remain to its right, so that cell
// cannot turn into an uninitialized redundant tail.
pub proof fn active_persists<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, i: int)
    requires wf(b), progress(a,b), active(a,i),
    ensures active(b,i),
{
    if !live(a,i) {
        assert(i < (N as int) - 1 && a.ptrs[i+2] != 0);
        assert(b.ptrs[i+2] != 0);
    } else {
        let j = choose |j: int| i <= j < N && live(b,j)
            && b.keys[j] == a.keys[i] && b.ptrs[j+1] == a.ptrs[i+1];
        if j == i { assert(live(b,i)); }
        else {
            assert(i < (N as int) - 1);
            if b.ptrs[i+2] == 0 {
                if i+2 < j+1 { assert(b.ptrs[j+1] == 0); }
                assert(false);
            }
        }
    }
}
pub proof fn transition_reflexive<const N: usize, const P: usize>(a: Node<N,P>, excluded: u64)
    requires wf(a), excludes(a,excluded), ensures transition(a,a,excluded),
{
    progress_reflexive(a);
}
pub proof fn transition_transitive<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, c: Node<N,P>, excluded: u64)
    requires transition(a,b,excluded), transition(b,c,excluded),
    ensures transition(a,c,excluded),
{
    progress_transitive(a,b,c);
    assert forall |i: int| active(a,i) && active(c,i) implies a.keys[i] >= c.keys[i] by {
        active_persists(a,b,i);
        assert(a.keys[i] >= b.keys[i] && b.keys[i] >= c.keys[i]);
    }
}
pub closed spec fn trace_ok<const N: usize, const P: usize>(s: Seq<Node<N,P>>, excluded: u64) -> bool {
    s.len() > 0 && forall |t: int| 0 <= t < s.len()-1 ==>
        transition(#[trigger] s[t], s[t+1], excluded)
}
pub proof fn certify_trace<const N: usize, const P: usize>(s: Seq<Node<N,P>>, excluded: u64)
    requires s.len() > 0, forall |t: int| 0 <= t < s.len()-1 ==>
        transition(#[trigger] s[t],s[t+1],excluded),
    ensures trace_ok(s,excluded),
{ reveal(trace_ok); }
pub proof fn trace_monotonic<const N: usize, const P: usize>(s: Seq<Node<N,P>>, start: int, end: int, excluded: u64)
    requires trace_ok(s,excluded), 0 <= start < end < s.len(),
    ensures transition(s[start],s[end],excluded),
    decreases end-start,
{
    reveal(trace_ok);
    assert(transition(s[end-1],s[end],excluded));
    if end > start+1 {
        trace_monotonic(s,start,end-1,excluded);
        transition_transitive(s[start],s[end-1],s[end],excluded);
    }
}
// Exact specification of the executable body, including the callback after
// the last load, even when that load leads directly to a return.
pub open spec fn eval<const N: usize, const P: usize>(s: Seq<Node<N,P>>, t: int, i: int, key: u64) -> (u64,int)
    recommends 0 <= i <= N, 0 <= t, t+5*((N as int)-i) < s.len(),
    decreases (N as int)-i,
{
    if i >= N { (0,t) }
    else if s[t].ptrs[i+1] == 0 { (0,t+1) }
    else if s[t+1].keys[i] != key { eval(s,t+2,i+1,key) }
    else if s[t+2].ptrs[i+1] != s[t+3].ptrs[i]
        && s[t+4].keys[i] == key { (s[t+2].ptrs[i+1],t+5) }
    else { eval(s,t+5,i+1,key) }
}
pub open spec fn no_uninit_query<const N: usize, const P: usize>(n: Node<N,P>, key: u64) -> bool {
    forall |i: int| 0 <= i < N && !active(n,i) ==> n.keys[i] != key
}
pub open spec fn clean_trace<const N: usize, const P: usize>(s: Seq<Node<N,P>>, key: u64) -> bool {
    forall |t: int| 0 <= t < s.len() ==> no_uninit_query(#[trigger] s[t],key)
}
pub open spec fn binding<const N: usize, const P: usize>(n: Node<N,P>, key: u64, value: u64, lower: int) -> bool {
    exists |j: int| lower <= j < N && live(n,j) && n.keys[j] == key && n.ptrs[j+1] == value
}
pub proof fn binding_progress<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, key: u64, value: u64, lower: int)
    requires progress(a,b), binding(a,key,value,lower),
    ensures binding(b,key,value,lower),
{
    let i = choose |i: int| lower <= i < N && live(a,i)
        && a.keys[i] == key && a.ptrs[i+1] == value;
    let j = choose |j: int| i <= j < N && live(b,j)
        && b.keys[j] == a.keys[i] && b.ptrs[j+1] == a.ptrs[i+1];
    assert(lower <= j < N && live(b,j) && b.keys[j] == key && b.ptrs[j+1] == value);
}
// Same initialized key at the two endpoints forces the same key between.
pub proof fn key_between<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, c: Node<N,P>, i: int, excluded: u64)
    requires transition(a,b,excluded), transition(b,c,excluded), active(a,i), a.keys[i] == c.keys[i],
    ensures active(b,i), b.keys[i] == a.keys[i],
{
    active_persists(a,b,i);
    active_persists(b,c,i);
}
pub proof fn accepted_binding<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, c: Node<N,P>, d: Node<N,P>, e: Node<N,P>, i: int, key: u64, excluded: u64)
    requires 0 <= i < N, transition(a,b,excluded), transition(b,c,excluded),
        transition(c,d,excluded), transition(d,e,excluded), no_uninit_query(a,key),
        a.keys[i] == key, d.keys[i] == key, b.ptrs[i+1] != c.ptrs[i],
    ensures binding(e,key,b.ptrs[i+1],0), b.ptrs[i+1] != 0,
{
    transition_transitive(b,c,d,excluded);
    key_between(a,b,d,i,excluded);
    transition_transitive(a,b,c,excluded);
    key_between(a,c,d,i,excluded);
    if live(b,i) {
        assert(binding(b,key,b.ptrs[i+1],0));
        binding_progress(b,c,key,b.ptrs[i+1],0);
        binding_progress(c,d,key,b.ptrs[i+1],0);
        binding_progress(d,e,key,b.ptrs[i+1],0);
    } else {
        assert(b.ptrs[i+1] == b.ptrs[i]);
        if i == 0 { assert(false); }
        assert(b.ptrs[i] != 0);
        assert(b.ptrs[(i-1)+1] != 0 && b.ptrs[i+1] != 0);
        assert(b.ptrs[i-1] != b.ptrs[i] || b.ptrs[i] != b.ptrs[i+1]);
        assert(b.ptrs[i-1] != b.ptrs[i]);
        assert(live(b,i-1));
        assert(active(b,i-1));
        assert(b.keys[i-1] <= key);
        let prev_key = b.keys[i-1];
        let value = b.ptrs[i];
        assert(binding(b,prev_key,value,i-1));
        if prev_key == key {
            binding_progress(b,c,key,value,0);
            binding_progress(c,d,key,value,0);
            binding_progress(d,e,key,value,0);
        } else {
            let j = choose |j: int| i-1 <= j < N && live(c,j)
                && c.keys[j] == prev_key && c.ptrs[j+1] == value;
            if j >= i {
                if j > i { assert(active(c,j)); assert(c.keys[i] <= c.keys[j]); }
                assert(false);
            }
            assert(j == i-1);
            assert(c.ptrs[i] == b.ptrs[i+1]);
            assert(false);
        }
    }
}

pub proof fn binding_unique<const N: usize, const P: usize>(n: Node<N,P>, key: u64, v: u64, w: u64)
    requires wf(n), binding(n,key,v,0), binding(n,key,w,0), ensures v == w,
{
    let i = choose |i: int| 0 <= i < N && live(n,i) && n.keys[i] == key && n.ptrs[i+1] == v;
    let j = choose |j: int| 0 <= j < N && live(n,j) && n.keys[j] == key && n.ptrs[j+1] == w;
    if i < j { assert(n.keys[i] != n.keys[j]); }
    if j < i { assert(n.keys[j] != n.keys[i]); }
}
pub proof fn trace_state_valid<const N: usize, const P: usize>(s: Seq<Node<N,P>>, t: int, excluded: u64)
    requires trace_ok(s,excluded), s.len() > 1, 0 <= t < s.len(),
    ensures wf(s[t]), excludes(s[t],excluded),
{
    reveal(trace_ok);
    if t < s.len()-1 { assert(transition(s[t],s[t+1],excluded)); }
    else { assert(transition(s[t-1],s[t],excluded)); }
}
pub proof fn interval<const N: usize, const P: usize>(s: Seq<Node<N,P>>, a: int, b: int, excluded: u64)
    requires trace_ok(s,excluded), s.len() > 1, 0 <= a <= b < s.len(),
    ensures transition(s[a],s[b],excluded),
{
    if a < b { trace_monotonic(s,a,b,excluded); }
    else { trace_state_valid(s,a,excluded); transition_reflexive(s[a],excluded); }
}
pub proof fn skip_different_key<const N: usize, const P: usize>(a: Node<N,P>, b: Node<N,P>, i: int, key: u64, value: u64)
    requires 0 <= i < N, progress(a,b), a.keys[i] != key, binding(a,key,value,i),
    ensures binding(b,key,value,i+1),
{
    let j = choose |j: int| i <= j < N && live(a,j) && a.keys[j] == key && a.ptrs[j+1] == value;
    assert(j > i);
    assert(binding(a,key,value,i+1));
    binding_progress(a,b,key,value,i+1);
}
pub proof fn skip_rejected<const N: usize, const P: usize>(b: Node<N,P>, c: Node<N,P>, d: Node<N,P>, e: Node<N,P>, i: int, key: u64, value: u64)
    requires 0 <= i < N, progress(b,c), progress(c,d), progress(d,e),
        binding(b,key,value,i),
        b.ptrs[i+1] == c.ptrs[i] || d.keys[i] != key,
    ensures binding(e,key,value,i+1),
{
    let j = choose |j: int| i <= j < N && live(b,j) && b.keys[j] == key && b.ptrs[j+1] == value;
    if j > i {
        assert(binding(b,key,value,i+1));
        binding_progress(b,c,key,value,i+1);
        binding_progress(c,d,key,value,i+1);
    } else if b.ptrs[i+1] == c.ptrs[i] {
        binding_progress(b,c,key,value,i);
        let k = choose |k: int| i <= k < N && live(c,k) && c.keys[k] == key && c.ptrs[k+1] == value;
        if k == i { assert(c.ptrs[i+1] == c.ptrs[i]); assert(false); }
        assert(binding(c,key,value,i+1));
        binding_progress(c,d,key,value,i+1);
    } else {
        binding_progress(b,c,key,value,i);
        binding_progress(c,d,key,value,i);
        let k = choose |k: int| i <= k < N && live(d,k) && d.keys[k] == key && d.ptrs[k+1] == value;
        assert(k > i);
        assert(binding(d,key,value,i+1));
    }
    binding_progress(d,e,key,value,i+1);
}
pub proof fn null_no_binding<const N: usize, const P: usize>(n: Node<N,P>, i: int, key: u64, value: u64)
    requires wf(n), 0 <= i < N, n.ptrs[i+1] == 0,
    ensures !binding(n,key,value,i),
{
    if binding(n,key,value,i) {
        let j = choose |j: int| i <= j < N && live(n,j) && n.keys[j] == key && n.ptrs[j+1] == value;
        if j > i { assert(n.ptrs[j+1] == 0); }
        assert(false);
    }
}

pub proof fn eval_correct<const N: usize, const P: usize>(s: Seq<Node<N,P>>, t: int, i: int, key: u64, excluded: u64)
    requires trace_ok(s,excluded), clean_trace(s,key), s.len() > 1,
        0 <= i <= N, 0 <= t, t+5*((N as int)-i) < s.len(),
    ensures t <= eval(s,t,i,key).1 <= t+5*((N as int)-i),
        eval(s,t,i,key).0 != 0 ==> binding(s[eval(s,t,i,key).1],key,eval(s,t,i,key).0,0),
        forall |v: u64| binding(s[t],key,v,i) ==> eval(s,t,i,key).0 == v,
    decreases (N as int)-i,
{
    trace_state_valid(s,t,excluded);
    let cap: int = s[t].keys@.len() as int;
    if i == cap { }
    else if s[t].ptrs[i+1] == 0 {
        assert forall |v: u64| binding(s[t],key,v,i) implies eval(s,t,i,key).0 == v by {
            null_no_binding(s[t],i,key,v);
        }
    } else if s[t+1].keys[i] != key {
        interval(s,t,t+1,excluded);
        interval(s,t+1,t+2,excluded);
        eval_correct(s,t+2,i+1,key,excluded);
        assert forall |v: u64| binding(s[t],key,v,i) implies eval(s,t,i,key).0 == v by {
            binding_progress(s[t],s[t+1],key,v,i);
            skip_different_key(s[t+1],s[t+2],i,key,v);
        }
    } else {
        interval(s,t,t+2,excluded);
        interval(s,t+1,t+2,excluded);
        interval(s,t+2,t+3,excluded);
        interval(s,t+3,t+4,excluded);
        interval(s,t+4,t+5,excluded);
        if s[t+2].ptrs[i+1] != s[t+3].ptrs[i] && s[t+4].keys[i] == key {
            accepted_binding(s[t+1],s[t+2],s[t+3],s[t+4],s[t+5],i,key,excluded);
            interval(s,t,t+5,excluded);
            assert forall |v: u64| binding(s[t],key,v,i) implies eval(s,t,i,key).0 == v by {
                assert(binding(s[t],key,v,0));
                binding_progress(s[t],s[t+5],key,v,0);
                binding_unique(s[t+5],key,v,s[t+2].ptrs[i+1]);
            }
        } else {
            eval_correct(s,t+5,i+1,key,excluded);
            assert forall |v: u64| binding(s[t],key,v,i) implies eval(s,t,i,key).0 == v by {
                binding_progress(s[t],s[t+2],key,v,i);
                skip_rejected(s[t+2],s[t+3],s[t+4],s[t+5],i,key,v);
            }
        }
    }
}
}
