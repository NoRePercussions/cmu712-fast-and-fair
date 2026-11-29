//! Each callback can advance the writer by any number of events between loads.
use vstd::prelude::*;
use super::search_over_delete as backward;
use super::search_over_insert as forward;
use forward::Node;
#[cfg(verus_keep_ghost)]
use super::spec::*;

verus! {

pub trait Interference<const N: usize, const P: usize> {
    spec fn trace(&self) -> Seq<Node<N,P>>;
    spec fn clock(&self) -> int;

    fn advance(&mut self, node: &mut Node<N,P>)
        requires 0 <= old(self).clock() < old(self).trace().len()-1,
            forward::same(*old(node),old(self).trace()[old(self).clock()]),
        ensures self.trace() == old(self).trace(), self.clock() == old(self).clock()+1,
            forward::same(*node,self.trace()[self.clock()]);
}

fn scan_forward<const N: usize, const P: usize, F: Interference<N,P>>(
    node: &mut Node<N,P>, writer: &mut F, key: u64, i: usize,
) -> (value: u64)
    requires P as int == N as int + 1, i <= N,
        0 <= old(writer).clock(),
        old(writer).clock()+5*((N as int)-i) < old(writer).trace().len(),
        forward::same(*old(node),old(writer).trace()[old(writer).clock()]),
    ensures writer.trace() == old(writer).trace(),
        forward::same(*node,writer.trace()[writer.clock()]),
        (value,writer.clock()) == forward::eval(old(writer).trace(),old(writer).clock(),i as int,key),
        old(writer).clock() <= writer.clock() <= old(writer).clock()+5*((N as int)-i),
    decreases (N as int)-i,
{
    if i == N { return 0; }
    let guard = node.ptrs[i+1];
    writer.advance(node);
    if guard == 0 { return 0; }
    let observed = node.keys[i];
    writer.advance(node);
    if observed == key {
        let candidate = node.ptrs[i+1];
        writer.advance(node);
        let prev = node.ptrs[i];
        writer.advance(node);
        let again = node.keys[i];
        writer.advance(node);
        if candidate != prev && again == key { return candidate; }
    }
    scan_forward(node,writer,key,i+1)
}

proof fn forward_prefix<const N: usize, const P: usize>(
    s: Seq<Node<N,P>>, padded: Seq<Node<N,P>>, t: int, i: int, key: u64,
)
    requires 0 <= i <= N, 0 <= t,
        t+5*((N as int)-i) < s.len(),
        t+5*((N as int)-i) < padded.len(),
        forall |j: int| t <= j <= forward::eval(s,t,i,key).1 ==>
            forward::same(s[j],#[trigger] padded[j]),
    ensures t <= forward::eval(s,t,i,key).1,
        forward::eval(s,t,i,key) == forward::eval(padded,t,i,key),
    decreases (N as int)-i,
{
    let cap: int = s[t].keys@.len() as int;
    if i < cap {
        forward_end(s,t,i,key);
        assert(forward::same(s[t],padded[t]));
        if s[t].ptrs[i+1] != 0 {
            assert(forward::same(s[t+1],padded[t+1]));
            if s[t+1].keys[i] != key {
                forward_prefix(s,padded,t+2,i+1,key);
            } else {
                assert(forward::same(s[t+2],padded[t+2]));
                assert(forward::same(s[t+3],padded[t+3]));
                assert(forward::same(s[t+4],padded[t+4]));
                if s[t+2].ptrs[i+1] == s[t+3].ptrs[i] || s[t+4].keys[i] != key {
                    forward_prefix(s,padded,t+5,i+1,key);
                }
            }
        }
    }
}

proof fn forward_end<const N: usize, const P: usize>(
    s: Seq<Node<N,P>>, t: int, i: int, key: u64,
)
    requires 0 <= i <= N, 0 <= t, t+5*((N as int)-i) < s.len(),
    ensures forward::eval(s,t,i,key).1 >= t + (
        if i == N { 0int } else { if s[t].ptrs[i+1] == 0 { 1 } else if s[t+1].keys[i] != key { 2 } else { 5 } }),
    decreases (N as int)-i,
{
    let cap: int = s[t].keys@.len() as int;
    if i < cap && s[t].ptrs[i+1] != 0 {
        if s[t+1].keys[i] != key { forward_end(s,t+2,i+1,key); }
        else if s[t+2].ptrs[i+1] == s[t+3].ptrs[i] || s[t+4].keys[i] != key {
            forward_end(s,t+5,i+1,key);
        }
    }
}

fn scan_backward<const N: usize, const P: usize, F: Interference<N,P>>(
    node: &mut Node<N,P>, writer: &mut F, key: u64, limit: usize,
) -> (value: u64)
    requires P as int == N as int + 1, limit <= N,
        0 <= old(writer).clock(),
        old(writer).clock()+4*(limit) < old(writer).trace().len(),
        forward::same(*old(node),old(writer).trace()[old(writer).clock()]),
    ensures writer.trace() == old(writer).trace(),
        forward::same(*node,writer.trace()[writer.clock()]),
        (value,writer.clock()) == backward::eval(old(writer).trace(),old(writer).clock(),limit as int,key),
        old(writer).clock() <= writer.clock() <= old(writer).clock()+4*(limit),
    decreases limit,
{
    if limit == 0 { return 0; }
    let i = limit-1;
    let observed = node.keys[i];
    writer.advance(node);
    if observed == key {
        let prev = node.ptrs[i];
        writer.advance(node);
        let candidate = node.ptrs[i+1];
        writer.advance(node);
        let again = node.keys[i];
        writer.advance(node);
        if candidate != 0 && candidate != prev && again == key { return candidate; }
    }
    scan_backward(node,writer,key,i)
}

proof fn backward_prefix<const N: usize, const P: usize>(
    s: Seq<Node<N,P>>, padded: Seq<Node<N,P>>, t: int, limit: int, key: u64,
)
    requires 0 <= limit <= N, 0 <= t,
        t+4*(limit) < s.len(),
        t+4*(limit) < padded.len(),
        forall |j: int| t <= j <= backward::eval(s,t,limit,key).1 ==>
            forward::same(s[j],#[trigger] padded[j]),
    ensures t <= backward::eval(s,t,limit,key).1,
        backward::eval(s,t,limit,key) == backward::eval(padded,t,limit,key),
    decreases limit,
{
    if limit > 0 {
        backward_end(s,t,limit,key);
        assert(forward::same(s[t],padded[t]));
        let i = limit-1;
        if s[t].keys[i] != key {
            backward_prefix(s,padded,t+1,i,key);
        } else {
            assert(forward::same(s[t+1],padded[t+1]));
            assert(forward::same(s[t+2],padded[t+2]));
            assert(forward::same(s[t+3],padded[t+3]));
            if s[t+2].ptrs[i+1] == 0 || s[t+2].ptrs[i+1] == s[t+1].ptrs[i]
                || s[t+3].keys[i] != key {
                backward_prefix(s,padded,t+4,i,key);
            }
        }
    }
}

proof fn backward_end<const N: usize, const P: usize>(
    s: Seq<Node<N,P>>, t: int, limit: int, key: u64,
)
    requires 0 <= limit <= N, 0 <= t, t+4*(limit) < s.len(),
    ensures backward::eval(s,t,limit,key).1 >= t + (
        if limit == 0 { 0int } else { if s[t].keys[limit-1] != key { 1 } else { 4 } }),
    decreases limit,
{
    if limit > 0 {
        let i = limit-1;
        if s[t].keys[i] != key { backward_end(s,t+1,i,key); }
        else if s[t+2].ptrs[i+1] == 0 || s[t+2].ptrs[i+1] == s[t+1].ptrs[i]
            || s[t+3].keys[i] != key {
            backward_end(s,t+4,i,key);
        }
    }
}

#[verifier::opaque]
pub open spec fn result_at<const N: usize, const P: usize>(
    node: Node<N,P>, key: u64, value: u64,
) -> bool {
    if value == 0 {
        forall |v: u64| !forward::binding(node,key,v,0)
    } else {
        forward::binding(node,key,value,0)
    }
}

/// Extend the accepted window with stutters to meet the directional evaluator's
/// worst-case load budget. No load in this attempt uses an added state.
proof fn accepted<const N: usize, const P: usize>(
    s: Seq<Node<N,P>>, start: int, end: int, key: u64, excluded: u64, value: u64,
) -> (t: int)
    requires sampled_trace(s,excluded,key), P as int == N as int + 1,
        0 <= start < end < s.len(), start+1+5*(N as int) < s.len(),
        s[start].direction == s[end].direction,
        (value,end) == if s[start].direction % 2 == 0 {
            forward::eval(s,start+1,0,key)
        } else {
            backward::eval(s,start+1,N as int,key)
        },
    ensures start <= t <= end, result_at(s[t],key,value),
{
    reveal(sampled_trace);
    reveal(result_at);
    let epoch = s[start].direction;
    let padded = Seq::new(s.len(), |i: int| if i < start { s[start] }
        else if i > end { s[end] } else { s[i] });
    assert forall |i: int| 0 <= i < padded.len() implies
        forward::no_uninit_query(#[trigger] padded[i],key) by {
        let j = if i < start { start } else if i > end { end } else { i };
        assert(padded[i] == s[j]);
    }
    assert forall |i: int| 0 <= i < padded.len()-1 implies
        writer_transition(#[trigger] padded[i],padded[i+1],epoch,excluded) by {
        if i < start {
            assert(padded[i] == s[start] && padded[i+1] == s[start]);
            forward::transition_reflexive(s[start],excluded);
        } else if i >= end {
            assert(padded[i] == s[end] && padded[i+1] == s[end]);
            forward::transition_reflexive(s[end],excluded);
        } else {
            counter_monotone(s,start,i);
            counter_monotone(s,i,i+1);
            counter_monotone(s,i+1,end);
            assert(s[i].direction == epoch && s[i+1].direction == epoch);
            assert(writer_transition(s[i],s[i+1],epoch,excluded));
            assert(padded[i] == s[i] && padded[i+1] == s[i+1]);
        }
    }
    assert forall |i: int| start+1 <= i <= end implies
        forward::same(s[i],#[trigger] padded[i]) by { assert(padded[i] == s[i]); }
    assert(padded[start+1] == s[start+1] && padded[end] == s[end]);
    if epoch % 2 == 0 {
        forward_prefix(s,padded,start+1,0,key);
        assert forall |i: int| 0 <= i < padded.len()-1 implies
            forward::transition(#[trigger] padded[i],padded[i+1],excluded) by {
            assert(writer_transition(padded[i],padded[i+1],epoch,excluded));
        }
        forward::certify_trace(padded,excluded);
        forward::eval_correct(padded,start+1,0,key,excluded);
        let t = if value == 0 { start+1 } else { end };
        assert(start <= t <= end &&
            (value != 0 ==> forward::binding(s[t],key,value,0))
            && (value == 0 ==> forall |v: u64| !forward::binding(s[t],key,v,0)));
        t
    } else {
        backward_prefix(s,padded,start+1,N as int,key);
        assert forall |i: int| 0 <= i < padded.len()-1 implies
            backward::transition(#[trigger] padded[i],padded[i+1],excluded) by {
            assert(writer_transition(padded[i],padded[i+1],epoch,excluded));
        }
        backward::certify_trace(padded,excluded);
        assert(backward::below(padded[start+1],key,N as int));
        backward::eval_correct(padded,start+1,N as int,key,excluded);
        let t = if value == 0 { end } else { start+1 };
        assert(start <= t <= end &&
            (value != 0 ==> forward::binding(s[t],key,value,0))
            && (value == 0 ==> forall |v: u64| !forward::binding(s[t],key,v,0)));
        t
    }
}

/// The finite callback recording has a quiet suffix long enough to finish
/// the last retry. The suffix is used only for the termination argument.
pub fn search<const N: usize, const P: usize, F: Interference<N,P>>(
    node: &mut Node<N,P>, writer: &mut F, key: u64, Ghost(excluded): Ghost<u64>,
    Ghost(quiet): Ghost<int>,
) -> (value: u64)
    requires P as int == N as int + 1,
        sampled_trace(old(writer).trace(),excluded,key),
        0 <= old(writer).clock() <= quiet,
        quiet+2*(1+5*(N as int)) < old(writer).trace().len(),
        forall |i: int| quiet <= i < old(writer).trace().len() ==>
            (#[trigger] old(writer).trace()[i]).direction == old(writer).trace()[quiet].direction,
        forward::same(*old(node),old(writer).trace()[old(writer).clock()]),
    ensures writer.trace() == old(writer).trace(),
        old(writer).clock() < writer.clock() < writer.trace().len(),
        forward::same(*node,writer.trace()[writer.clock()]),
        exists |t: int| old(writer).clock() <= t <= writer.clock() &&
            #[trigger] result_at(writer.trace()[t],key,value),
{
    let ghost s = writer.trace();
    let ghost initial = writer.clock();
    loop
        invariant writer.trace() == s, s == old(writer).trace(), initial == old(writer).clock(),
            P as int == N as int + 1,
            sampled_trace(s,excluded,key),
            0 <= initial <= writer.clock() <= quiet+1+5*(N as int),
            0 <= quiet, quiet+2*(1+5*(N as int)) < s.len(),
            forall |i: int| quiet <= i < s.len() ==> (#[trigger] s[i]).direction == s[quiet].direction,
            forward::same(*node,s[writer.clock()]),
        decreases s.len()-writer.clock(),
    {
        let ghost start = writer.clock();
        let epoch = node.direction;
        writer.advance(node);
        let value = if epoch % 2 == 0 {
            scan_forward(node,writer,key,0)
        } else {
            scan_backward(node,writer,key,N)
        };
        if node.direction == epoch {
            proof {
                let end = writer.clock();
                let t = accepted(s,start,end,key,excluded,value);
                assert(initial <= t <= end);
                assert(exists |i: int| initial <= i <= end &&
                    #[trigger] result_at(s[i],key,value));
            }
            return value;
        }
        assert(start < quiet) by {
            if start >= quiet { assert(s[start].direction == s[writer.clock()].direction); }
        }
    }
}
}
