# fastbug: three bugs in FAST & FAIR's lock-free search

The lock-free search of FAST & FAIR (Hwang et al., FAST '18, **Algorithm 3**)
violates three properties. For each one, this directory contains a Go
reproduction written in the Goose subset, and a Perennial (Lean) proof that
the reproduction misbehaves:

| # | Property violated | Witness | Theorem |
|---|---|---|---|
| 1 | A search never returns a value that was never associated with its key (concurrent inserts) | `Search(30)` returns 555, key 25's value | `wp_ExposeBug` |
| 2 | A search finds a key that is present throughout a sequence of inserts | `Search(10)` reports 10 absent during `Insert(5)` | `wp_ExposeMissInsert` |
| 3 | A search finds a key that is present throughout a sequence of deletes | `Search(30)` reports 30 absent during `DeleteCntFirst(10)` | `wp_ExposeMissDelete` |

Bug 3 depends on a choice the paper leaves open: when a delete updates
`node.cnt`. The C++ code makes the safe choice (see below).

All three witnesses use the same leaf: 10→110, 20→120, 30→130.

## Bug 1: a search returns another key's value

A reader runs `Search(30)` while one writer runs `Insert(25, 555)` and then
`Insert(5, 556)`:

| step | reader (Algorithm 3) | writer (Algorithm 1) | slot 2 | slot 3 |
|---|---|---|---|---|
| 1 | scans slots 0–2 | | (30, 130) | end |
| 2 | | Insert 25 shifts 30 right and writes key 25, not yet its pointer | (25, **120**) dup | (30, 130) |
| 3 | slot 3: reads key 30, then the **left** pointer `ptr2 = 120` | | | |
| 4 | | commits 25 (`ptr2 = 555`); Insert 5 starts shifting 30 again: `ptr4 = 130`, `key4 = 30`, `ptr3 = 555` | (25, 555) | (30, **555**) dup |
| 5 | reads the **right** pointer `ptr3 = 555`; `555 ≠ 120`, key still 30 → **returns 555** | | | |

At step 5, slot 3 is a transient duplicate: its pointer was just copied from
slot 2, so FAST considers it invalid. The validity test compares it with a
left pointer read *before* the copy, so the test passes. 555 belongs to key 25.

The cause is the order of the two pointer reads in the validity check, "left
pointer ≠ right pointer". Each read is atomic, but the pair is not, and
reading the left pointer first lets it be stale.

| Code | Read order | Affected |
|---|---|---|
| Paper, Algorithm 3 line 7 | `records[i].ptr ≠ (t ← records[i+1].ptr)`: left, then right | yes |
| DICL C++ `linear_search` (`concurrent/src/btree.h` l. 779, 790) | `records[i-1].ptr != (t = records[i].ptr)`: operands of `!=` are unsequenced in C++, so either order can be compiled | yes, if compiled left first |
| Rena's `fast.go` | forward scan: left (l. 165), then right (l. 169) | yes (forward); its backward scan reads right first |
| My `fastfair` (earlier version) | left, then right | yes. **Fixed** in the current version |
| Tucker's `fast_plain_2.rs` `get_forward`/`get_backward` | candidate (right), then prev (left) | the exhaustive search found no violation for this order |

**Fix:** read the right pointer (the candidate value) **before** the left
pointer (`SearchFixed`). While the switch counter stays even, writers only
insert, and an insert's shift changes a key's left pointer only after changing
the key itself. So if the key reads the same before and after, the left
pointer read after the candidate is at least as new as the candidate, and a
copied candidate is caught. Deletes make the counter odd, which reverses the
scan or restarts it.

## Bug 2: a search misses a key during inserts

A reader runs `Search(10)` while the writer runs `Insert(5, 556)`, which adds
a new smallest key:

| step | reader | writer | slot 0 |
|---|---|---|---|
| 1 | reads switch = 0: scan left to right | | (10, 110) |
| 2 | | moves the end marker, shifts 30, 20, 10 one slot right, then invalidates slot 0 by copying the pointer on its left: the leaf's **leftmost pointer, NULL** | (10, **NULL**) |
| 3 | reads `ptr0 = NULL`: end of the array (Algorithm 3 line 6); switch still 0 → **returns not found** | | |

Key 10 is in the leaf the whole time: at step 3 it is at slot 1. FAST
invalidates a slot by making its pointer equal to the pointer on its left,
and for slot 0 that is the node's leftmost pointer, which a leaf leaves NULL.
Algorithm 3's loop `for i ← 0; records[i].ptr ≠ NULL` then reads that NULL
as the end of the array. One insert is enough. The exhaustive test also finds
the miss in longer insert sequences that include an insert at the front.

- **Affected:** the paper's Algorithm 3, and Rena's `fast.go` (its slot-0
  insert stores `LeftmostPtr`, nil for a leaf, and its forward loop stops at
  nil). Tucker's Rust has the same pattern whenever a leaf's `leftmost` is 0.
- **Not affected:** the C++ `linear_search`, which checks slot 0 separately
  and starts its loop at slot 1. My `fastfair` isn't affected either: leaves
  store a non-NULL sentinel in `leftmost`.
- **Note:** `SearchFixed` only fixes bug 1; it still has this bug.

## Bug 3: a search misses a key during deletes

Algorithm 3's right-to-left scan, used after deletes, starts at
`node.cnt − 1` (line 17). The paper never says when a delete updates
`node.cnt`. Section 3.5 only says deletion runs "in reverse order of
insertion", and there is no pseudocode. `DeleteCntFirst` decrements `cnt`
before shifting. A reader runs `Search(30)` while the writer runs
`DeleteCntFirst(10)`:

| step | reader | writer | slot 2 |
|---|---|---|---|
| 1 | | sets switch = 1 (a delete is running) | (30, 130) |
| 2 | reads switch = 1: scan right to left | | |
| 3 | | sets `cnt = 2`, before any entry has moved | (30, 130) |
| 4 | reads `cnt = 2`, scans slots 1 and 0 (20, 10); switch still 1 → **returns not found** | | (30, 130) |

30 stays at slot 2 until the shift reaches it, but the scan starts at slot 1.
The switch counter doesn't change again, so the reader doesn't retry.

- **Safe order:** update `cnt` after the shift (`Delete`); the exhaustive test
  finds no miss with it.
- **The C++ code** uses the safe order: `remove_key` decrements its count
  (`last_index`) after the shift loop (`concurrent/src/btree.h` l. 236–237).

## Evidence

**Go (`go test ./...`, about 20 s):**
- `TestExposeBug`, `TestExposeMissInsert`, `TestExposeMissDelete`: the three
  schedules misbehave as described.
- `TestScheduleMatchesCode`, `TestMissSchedulesMatchCode`: the initial node is
  what `Insert` builds, and each writer's stores are the ones its schedule
  assumes.
- `TestExhaustiveSearch` / `TestExhaustiveSearchFixed` (bug 1): every
  interleaving of the search with the writer's stores, replaying the real Go
  code. The bug 1 scenario gives 50 of 28,274 runs returning a wrong value.
  `SearchFixed` returns no wrong value in any scenario.
- `TestExhaustiveMisses` (bugs 2 and 3), for every key that stays present:
  - `Search` during inserts misses keys in 6 (scenario, key) pairs.
  - During `DeleteCntFirst` it misses keys in 4 pairs.
  - During `Delete` (count updated last) it misses none in 760,713 runs.
- `FASTBUG_FULL=1 go test ./fastbug -timeout 60m` adds 36 more scenarios to
  the bug 1 tests (about 10 minutes). Result: `Search` has wrong values in 2
  (scenario, key) pairs out of 126 million runs; `SearchFixed` has none in
  110 million runs.

**Perennial (`proof/ExposeBug.lean`):** three theorems of the same form:

```lean
theorem wp_ExposeBug        (Φ : val → IProp GF) : ⊢ Φ #true -∗ WP (App (Val (@! ExposeBug))        (Val #())) {{ Φ }}
theorem wp_ExposeMissInsert (Φ : val → IProp GF) : ⊢ Φ #true -∗ WP (App (Val (@! ExposeMissInsert)) (Val #())) {{ Φ }}
theorem wp_ExposeMissDelete (Φ : val → IProp GF) : ⊢ Φ #true -∗ WP (App (Val (@! ExposeMissDelete)) (Val #())) {{ Φ }}
```

Each says that if the Go function returns, it returns `true`. `ExposeBug`
returns `Search(30) == 555`, `ExposeMissInsert` returns `Search(10) == 0`, and
`ExposeMissDelete` returns `Search(30) == 0`. All three depend only on Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), checked by
`#print axioms` at the end of the file. The trusted part is Goose's
translation of the Go code and Perennial's Go semantics.

As a sanity check, switching `ExposeMissDelete` to the safe `Delete` makes its
proof fail at the last step (the search then finds 30, so the function returns
`false`), while the other two proofs are unaffected.

How the proofs work: the record-and-replay memory `Mem` gets specs proved
once (`wp_NewMem`, `Mem.wp_Store_w`, `Mem.wp_Load_w`, `wp_NewReplayMem`,
`Mem.wp_Load_r`, the last with a loop invariant over the replayed stores).
Each theorem then checks one concrete run step by step: each load and store
goes through its spec, with `simp` computing the concrete state; each loop is
unfolded one iteration at a time (`wp_for_unfold`); and each `if` is decided
on concrete values.

### What the proofs do and don't show

- Each is a proof about **one interleaving**, made deterministic by the replay
  harness. Perennial proves facts about all executions of a program, so the
  way to show that a bad execution exists is to prove that a program forcing
  that execution misbehaves.
- The insert, delete and search code is unchanged; only the memory under it
  is instrumented. Each `Load`/`Store` is one atomic step, as the paper assumes
  of 8-byte accesses, and replaying writer stores between reader loads is
  exactly an interleaving of the two threads' atomic steps. The single writer
  matches the paper: writers hold the node lock, readers take none.
- WP is partial correctness: each theorem says that if the function returns,
  it returns `true` (and never gets stuck or panics). `go test` shows they
  return.
- Bug 3 is a bug of `DeleteCntFirst`, one of the implementations the paper
  allows. The theorem shows the paper's specification is incomplete, not that
  every implementation of it misses keys.
- None of this proves a fixed search correct. That is the actual verification
  task, and the exhaustive tests are only evidence for it. The `Mem` specs
  here (especially `Mem.wp_Load_r`) are not reusable for that proof, which
  needs a concurrent invariant over the node instead of a replayed schedule.

## Layout and reproduction

```
fastbug/mem.go          record-and-replay memory (Mem)
fastbug/node.go         Insert (Alg. 1), Delete and DeleteCntFirst (§3.5),
                        Search (Alg. 3), SearchFixed
fastbug/bug.go          InitialNode and the three witnesses with their schedules
fastbug/*_test.go       witness and exhaustive interleaving tests
translation/            goose + proofgen output (regenerate with ./goose.sh)
proof/ExposeBug.lean    the Perennial proofs (all three theorems)
```

To check the proofs, use Perennial (branch `lean`, checked at `c4a24e3`,
which needs Lean 4.34.1 and Go 1.26 for goose):

```
cp translation/Code/fastbug/fastbug.lean           $PERENNIAL/Perennial/Code/fastbug/
cp translation/GeneratedProof/fastbug/fastbug.lean $PERENNIAL/Perennial/GeneratedProof/fastbug/
cp proof/ExposeBug.lean                            $PERENNIAL/Perennial/Proof/fastbug/
cd $PERENNIAL && lake build Perennial.Proof.fastbug.ExposeBug
```

The first build compiles Perennial's core (about 1,500 modules; under an hour
on 2 cores); the proofs themselves take about 100 seconds. The `module`
header and imports follow Perennial's layout. The package imports nothing
(no `sync`, no `pmem`), so no trusted models are needed.
