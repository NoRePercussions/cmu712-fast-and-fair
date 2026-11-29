use vstd::prelude::*;

verus! {
// Internal-node representation: keys[i] separates ptrs[i] and ptrs[i+1].
// This models a single observation, not an interleaved reader execution.
pub open spec fn visible(keys: Seq<int>, ptrs: Seq<int>) -> Seq<(int, int)>
    recommends ptrs.len() == keys.len() + 1,
    decreases keys.len(),
{
    if keys.len() == 0 { Seq::empty() }
    else {
        let tail = visible(keys.drop_first(), ptrs.drop_first());
        if ptrs[0] == ptrs[1] { tail }
        else { seq![(keys[0], ptrs[1])] + tail }
    }
}

// The masking property holds at any position, including behind a live prefix.
pub proof fn masked_at(keys: Seq<int>, ptrs: Seq<int>, i: int, replacement: int)
    requires ptrs.len() == keys.len() + 1,
        0 <= i < keys.len(), ptrs[i] == ptrs[i + 1],
    ensures visible(keys, ptrs) == visible(keys.update(i, replacement), ptrs),
    decreases i,
{
    reveal(visible);
    if i > 0 {
        assert(keys.update(i, replacement).drop_first()
            =~= keys.drop_first().update(i - 1, replacement));
        masked_at(keys.drop_first(), ptrs.drop_first(), i - 1, replacement);
    } else {
        assert(keys.update(i, replacement).drop_first() =~= keys.drop_first());
    }
}

// Moving the duplicate-pointer gap one position left preserves the view.
pub proof fn move_gap(keys: Seq<int>, ptrs: Seq<int>, i: int)
    requires ptrs.len() == keys.len() + 1,
        0 <= i < keys.len() - 1,
        keys[i] == keys[i + 1], ptrs[i + 1] == ptrs[i + 2],
    ensures visible(keys, ptrs) == visible(keys, ptrs.update(i + 1, ptrs[i])),
    decreases i,
{
    reveal_with_fuel(visible, 3);
    if i == 0 {
        assert(ptrs.update(1, ptrs[0]).drop_first().drop_first()
            =~= ptrs.drop_first().drop_first());
    } else {
        assert(ptrs.update(i + 1, ptrs[i]).drop_first()
            =~= ptrs.drop_first().update(i, ptrs.drop_first()[i - 1]));
        move_gap(keys.drop_first(), ptrs.drop_first(), i - 1);
    }
}

pub proof fn delete_window(keys: Seq<int>, ptrs: Seq<int>, gap: int)
    requires ptrs.len() == keys.len() + 1, 0 <= gap < keys.len() - 1,
        ptrs[gap] == ptrs[gap + 1],
    ensures
        visible(keys, ptrs) == visible(keys.update(gap, keys[gap + 1]), ptrs),
        visible(keys, ptrs) == visible(keys.update(gap, keys[gap + 1]),
            ptrs.update(gap + 1, ptrs[gap + 2])),
{
    let k = keys.update(gap, keys[gap + 1]);
    let p = ptrs.update(gap + 1, ptrs[gap + 2]);
    masked_at(keys, ptrs, gap, keys[gap + 1]);
    move_gap(k, p, gap);
    assert(p.update(gap + 1, p[gap]) =~= ptrs);
}

// Insert into the logical sequence at a PHYSICAL masked slot.
pub open spec fn inserted_view(keys: Seq<int>, ptrs: Seq<int>, pos: int,
    key: int, ptr: int) -> Seq<(int, int)>
    recommends ptrs.len() == keys.len() + 1, 0 <= pos < keys.len(),
    decreases pos,
{
    if pos <= 0 { seq![(key, ptr)] + visible(keys.drop_first(), ptrs.drop_first()) }
    else {
        let tail = inserted_view(keys.drop_first(), ptrs.drop_first(), pos - 1, key, ptr);
        if ptrs[0] == ptrs[1] { tail } else { seq![(keys[0], ptrs[1])] + tail }
    }
}

// The commit pointer is fresh and the slot immediately to the right, if any,
// is live. This excludes a second pre-existing duplicate gap next to the commit.
pub proof fn insert_commit(keys: Seq<int>, ptrs: Seq<int>, pos: int, key: int, ptr: int)
    requires ptrs.len() == keys.len() + 1, 0 <= pos < keys.len(),
        ptrs[pos] == ptrs[pos + 1], ptr != ptrs[pos],
        pos + 1 < keys.len() ==> ptrs[pos + 1] != ptrs[pos + 2] && ptr != ptrs[pos + 2],
    ensures
        visible(keys.update(pos, key), ptrs) == visible(keys, ptrs),
        visible(keys.update(pos, key), ptrs.update(pos + 1, ptr))
            == inserted_view(keys, ptrs, pos, key, ptr),
    decreases pos,
{
    masked_at(keys, ptrs, pos, key);
    reveal_with_fuel(visible, 3);
    reveal(inserted_view);
    if pos == 0 {
        assert(keys.update(0, key).drop_first() =~= keys.drop_first());
        assert(ptrs.update(1, ptr).drop_first().drop_first()
            =~= ptrs.drop_first().drop_first());
    } else {
        assert(keys.update(pos, key).drop_first()
            =~= keys.drop_first().update(pos - 1, key));
        assert(ptrs.update(pos + 1, ptr).drop_first()
            =~= ptrs.drop_first().update(pos, ptr));
        insert_commit(keys.drop_first(), ptrs.drop_first(), pos - 1, key, ptr);
    }
}

// The same pointer store in reverse is deletion's logical commit.
pub proof fn delete_commit(keys: Seq<int>, ptrs: Seq<int>, pos: int)
    requires ptrs.len() == keys.len() + 1, 0 <= pos < keys.len(),
        ptrs[pos] != ptrs[pos + 1],
        pos + 1 < keys.len() ==> ptrs[pos] != ptrs[pos + 2]
            && ptrs[pos + 1] != ptrs[pos + 2],
    ensures visible(keys, ptrs) == inserted_view(keys, ptrs.update(pos + 1, ptrs[pos]),
        pos, keys[pos], ptrs[pos + 1]),
{
    let p = ptrs.update(pos + 1, ptrs[pos]);
    insert_commit(keys, p, pos, keys[pos], ptrs[pos + 1]);
    assert(keys.update(pos, keys[pos]) =~= keys);
    assert(p.update(pos + 1, ptrs[pos + 1]) =~= ptrs);
}
}
