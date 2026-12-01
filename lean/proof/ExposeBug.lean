/-
Machine-checked witnesses of three bugs in the lock-free search of FAST &
FAIR (Hwang et al., FAST '18, Algorithm 3). Each Go function (package
`fastbug`) builds the leaf {10 ↦ 110, 20 ↦ 120, 30 ↦ 130}, runs a writer
while recording every store, and then runs the paper's lock-free Search on a
fresh copy of the leaf whose loads replay the recorded stores according to a
fixed schedule, i.e. one concurrent interleaving of the reader with the
writer. Each theorem proves that the function returns `true`:

* `wp_ExposeBug`: during Insert(25, 555); Insert(5, 556), Search(30) returns
  555, the value of key 25, which key 30 never had.
* `wp_ExposeMissInsert`: during Insert(5, 556), Search(10) reports 10
  absent, although 10 is present throughout. Inserting a new smallest key
  stores the leaf's NULL leftmost pointer into slot 0, and Algorithm 3's scan
  stops at the first NULL pointer.
* `wp_ExposeMissDelete`: during DeleteCntFirst(10), Search(30) reports 30
  absent, although 30 is present throughout. Algorithm 3's right-to-left scan
  starts at node.cnt - 1, and the paper does not say when a delete updates
  node.cnt; with the decrement before the shift, the scan starts one slot
  short of 30.

Trusted: goose's translation of the Go code and Perennial's Go semantics.
Everything else is proved here: the replaying memory (`Mem`) is specified by
`wp_NewMem`, `Mem.wp_Store_w`, `Mem.wp_Load_w`, `wp_NewReplayMem` and
`Mem.wp_Load_r` (the latter with a loop invariant), and each concrete run is
checked step by step (`fb_run`), with each loop unfolded one iteration at a
time (`wp_for_unfold`).
-/
module

public import Perennial.GeneratedProof.fastbug.fastbug

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

/-! ## Unfolding one iteration of a loop

`wp_for` needs a loop invariant. To run a loop on concrete data we unfold it
one iteration at a time instead: after the body and the post statement, the
loop must be run again from the start. -/

section unfold
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]
attribute [local instance] pure_test_execute pure_test_continue pure_test_break

theorem wp_for_unfold (s : Stuckness) (E : CoPset) (cond body post : val) (Φ : val → IProp GF)
    (hcond : cond.isPanic = false) (hbody : body.isPanic = false) (hpost : post.isPanic = false) :
    WP (App (Val cond) (Val #())) @ s; E {{ v,
        if decide (v = #true) then
          WP (App (Val body) (Val #())) @ s; E {{ forPostcondition s E post
            (WP (App (App (App (Val doFor) (Val cond)) (Val body)) (Val post)) @ s; E {{ Φ }}) Φ }}
        else if decide (v = #false) then Φ executeVal else False }} ⊢
    WP (App (App (App (Val doFor) (Val cond)) (Val body)) (Val post)) @ s; E {{ Φ }} := by
  iintro Hloop1
  rw [doFor_unseal, forPostcondition_unseal]
  unfold forPostconditionDef
  wp_call
  wp_apply_core wp_wand $$ Hloop1
  iintro %c Hbody
  by_cases hc : c = #true
  · subst hc
    simp only [decide_true, ite_true]
    wp_pures
    wp_apply_core wp_wand $$ Hbody
    iintro %bc Hb
    icases Hb with (⟨%Hbc, HP⟩ | ⟨%Hbc, HP⟩ | ⟨%Hbc, HΦ⟩ | ⟨%v, %Hbc, HΦ⟩ | ⟨%p, %Hbc, HΦ⟩)
    · subst Hbc
      wp_pures
      wp_apply_core wp_wand $$ HP
      iintro %_ ⟨%_, HP⟩
      wp_pures
      wp_apply_core wp_wand $$ HP
      iintro %v HΦ
      cases hv : v.isPanic
      · wp_pures
        iexact HΦ
      · obtain ⟨p, rfl⟩ := val.isPanic_eq_true hv
        wp_pures
        iexact HΦ
    · subst Hbc
      wp_pures
      wp_apply_core wp_wand $$ HP
      iintro %_ ⟨%_, HP⟩
      wp_pures
      wp_apply_core wp_wand $$ HP
      iintro %v HΦ
      cases hv : v.isPanic
      · wp_pures
        iexact HΦ
      · obtain ⟨p, rfl⟩ := val.isPanic_eq_true hv
        wp_pures
        iexact HΦ
    · subst Hbc
      wp_pures
      iexact HΦ
    · subst Hbc
      rw [returnVal_unseal]
      simp only [returnValDef]
      wp_pures
      iexact HΦ
    · subst Hbc
      wp_pures
      iexact HΦ
  · by_cases hc' : c = #false
    · subst hc'
      have : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      simp only [_root_.decide_true, ite_true, this, decide_false, Bool.false_eq_true, ite_false]
      wp_pures
      iexact Hbody
    · simp only [hc, hc', decide_false, Bool.false_eq_true, ite_false]
      icases Hbody with %h
      exact h.elim

end unfold

/-- Step through a function or method call. -/
macro "fb_call" : tactic =>
  `(tactic| first | (wp_func_call; wp_call) | (wp_method_call; wp_call) | wp_call)

/-- Unfold the package's constants (`leftmostAddr`, `cntAddr`, ...). -/
macro "fb_consts" : tactic =>
  `(tactic| simp only [fastbug.fastbug.leftmostAddr, fastbug.fastbug.switchAddr,
    fastbug.fastbug.cntAddr, fastbug.fastbug.slots, fastbug.fastbug.NodeWords,
    fastbug.fastbug.LogCap])

/-- Step calls, pure steps, constants and anonymous allocations as far as they go. -/
macro "fb_steps" : tactic =>
  `(tactic| repeat (first | fb_call | wp_auto | wp_alloc_anon | go_type_set | fb_consts))

namespace fastbug.fastbug

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : fastbug.fastbug.Assumptions]

/-- The abstract state of a `Mem` in writer mode: its words, its store log
(`la`: addresses, `lv`: values) and the number of logged stores. -/
structure WState where
  ws : List w64
  la : List w64
  lv : List w64
  n : w64

/-- `m.Store(a, v)` in writer mode. -/
def WState.store (st : WState) (a v : w64) : WState :=
  ⟨st.ws.set (uint.nat a) v, st.la.set (uint.nat st.n) a, st.lv.set (uint.nat st.n) v, st.n + 1⟩

/-- The struct of a `Mem` in writer mode (not replaying, not tracing). -/
def wMem (wsl lasl lvsl : GoSlice) (n : w64) : Mem :=
  { words' := wsl, logAddr' := lasl, logVal' := lvsl, nlog' := n,
    replay' := false, srcAddr' := slice.nil, srcVal' := slice.nil,
    sched' := slice.nil, applied' := W64 0, reads' := W64 0,
    tracing' := false, trace' := slice.nil }

/-- A `Mem` in writer mode. -/
def ownW (m : Loc) (st : WState) : IProp GF := iprop(
  ∃ (wsl lasl lvsl : GoSlice),
    "Hm" ∷ (m ↦ wMem wsl lasl lvsl st.n : IProp GF) ∗
    "Hws" ∷ wsl ↦* st.ws ∗ "Hla" ∷ lasl ↦* st.la ∗ "Hlv" ∷ lvsl ↦* st.lv ∗
    "%Hlen" ∷ ⌜st.la.length = 64 ∧ st.lv.length = 64⌝)

theorem Mem.wp_Store_w (m : Loc) (st : WState) (a v : w64)
    (ha : uint.nat a < st.ws.length) (hn : uint.nat st.n < 64) :
    {{ (ownW m st : IProp GF) }}
      (App (App (Val (m @!! go.GoType.PointerType Mem.ty @!! go!"Store")) (Val #a)) (Val #v))
    {{ RET #(); (ownW m (st.store a v) : IProp GF) }} := by
  wp_start as H
  iNamed H
  unfold wMem
  ihave %Hwl := ownSlice_len _ _ _ $$ Hws
  ihave %Hal := ownSlice_len _ _ _ $$ Hla
  ihave %Hvl := ownSlice_len _ _ _ $$ Hlv
  wp_auto
  have hb : 0 ≤ sint.Z a ∧ sint.Z a < sint.Z wsl.len := by word
  simp only [hb, and_self, ↓reduceIte]
  wp_apply wp_store_slice_index wsl (sint.Z a) st.ws v $$ [Hws] with Hws
  · iframe; ipureintro; word
  have hb2 : 0 ≤ sint.Z st.n ∧ sint.Z st.n < sint.Z lasl.len := by word
  simp only [hb2, and_self, ↓reduceIte]
  wp_apply wp_store_slice_index lasl (sint.Z st.n) st.la a $$ [Hla] with Hla
  · iframe; ipureintro; word
  have hb3 : 0 ≤ sint.Z st.n ∧ sint.Z st.n < sint.Z lvsl.len := by word
  simp only [hb3, and_self, ↓reduceIte]
  wp_apply wp_store_slice_index lvsl (sint.Z st.n) st.lv v $$ [Hlv] with Hlv
  · iframe; ipureintro; word
  have e1 : (sint.Z a).toNat = uint.nat a := by word
  have e2 : (sint.Z st.n).toNat = uint.nat st.n := by word
  rw [e1, e2]
  iapply HΦ
  unfold ownW WState.store wMem
  iexists wsl, lasl, lvsl
  iframe
  ipureintro
  simp only [List.length_set]
  exact Hlen

theorem Mem.wp_Load_w (m : Loc) (st : WState) (a : w64) (ha : uint.nat a < st.ws.length) :
    {{ (ownW m st : IProp GF) }}
      (App (Val (m @!! go.GoType.PointerType Mem.ty @!! go!"Load")) (Val #a))
    {{ RET #(st.ws[uint.nat a]!); (ownW m st : IProp GF) }} := by
  wp_start as H
  iNamed H
  unfold wMem
  ihave %Hwl := ownSlice_len _ _ _ $$ Hws
  wp_auto
  have hb : 0 ≤ sint.Z a ∧ sint.Z a < sint.Z wsl.len := by word
  simp only [hb, and_self, ↓reduceIte]
  have e1 : (sint.Z a).toNat = uint.nat a := by word
  wp_apply wp_load_slice_index wsl (sint.Z a) st.ws _ (st.ws[uint.nat a]!) hb.1 $$ [Hws] with Hws
  · iframe; ipureintro; rw [e1]; simp only [getElem!_pos st.ws (uint.nat a) ha, List.getElem?_eq_getElem ha]
  wp_auto
  iapply HΦ
  unfold ownW wMem
  iexists wsl, lasl, lvsl
  iframe
  ipureintro; exact Hlen

theorem wp_NewMem (wsl : GoSlice) (ws : List w64) :
    {{ (wsl ↦* ws : IProp GF) }}
      (App (Val (@! NewMem)) (Val #wsl))
    {{ (m : Loc), RET #m;
        (ownW m ⟨ws, List.replicate 64 (W64 0), List.replicate 64 (W64 0), W64 0⟩ : IProp GF) }} := by
  wp_start as Hws
  fb_consts
  wp_auto
  wp_apply (wp_slice_make2 (V := w64) (W64 64)) as %sl1 ⟨Hs1, Hc1⟩
  · ipureintro; word
  wp_apply (wp_slice_make2 (V := w64) (W64 64)) as %sl2 ⟨Hs2, Hc2⟩
  · ipureintro; word
  iapply HΦ
  unfold ownW wMem
  iexists wsl, sl1, sl2
  dsimp only
  iframe
  ipureintro
  simp

/-- Perform the logged stores `i`, ..., `i+k-1` (addresses `la`, values `lv`)
on the words `ws`. -/
def applyLog (la lv : List w64) : List w64 → Nat → Nat → List w64
  | ws, _, 0 => ws
  | ws, i, k + 1 => applyLog la lv (ws.set (uint.nat la[i]!) lv[i]!) (i + 1) k

theorem applyLog_succ (la lv : List w64) (ws : List w64) (i k : Nat) :
    applyLog la lv ws i (k + 1) =
      (applyLog la lv ws i k).set (uint.nat la[i + k]!) lv[i + k]! := by
  induction k generalizing ws i with
  | zero => rfl
  | succ k ih =>
    rw [applyLog, ih, applyLog, show i + 1 + k = i + (k + 1) by omega]

theorem applyLog_length (la lv : List w64) (ws : List w64) (i k : Nat) :
    (applyLog la lv ws i k).length = ws.length := by
  induction k generalizing ws i with
  | zero => rfl
  | succ k ih => rw [applyLog, ih, List.length_set]

/-- The abstract state of a `Mem` in replay mode: its words, the writer's log
it replays, the schedule, and how many logged stores and loads it has done. -/
structure RState where
  ws : List w64
  la : List w64
  lv : List w64
  sched : List w64
  applied : w64
  reads : w64

/-- The struct of a replaying `Mem`. -/
def rMem (wsl rla rlv wla wlv ssl : GoSlice) (applied reads : w64) : Mem :=
  { words' := wsl, logAddr' := rla, logVal' := rlv, nlog' := W64 0,
    replay' := true, srcAddr' := wla, srcVal' := wlv,
    sched' := ssl, applied' := applied, reads' := reads,
    tracing' := false, trace' := slice.nil }

/-- A `Mem` in replay mode (its own, unused, log slices are not tracked). -/
def ownR (m : Loc) (st : RState) : IProp GF := iprop(
  ∃ (wsl rla rlv wla wlv ssl : GoSlice),
    "Hm" ∷ (m ↦ rMem wsl rla rlv wla wlv ssl st.applied st.reads : IProp GF) ∗
    "Hws" ∷ wsl ↦* st.ws ∗ "Hla" ∷ wla ↦* st.la ∗ "Hlv" ∷ wlv ↦* st.lv ∗
    "Hs" ∷ ssl ↦* st.sched)

/-- The number of logged stores that must be done before the next load. -/
def RState.target (st : RState) : w64 := st.sched[uint.nat st.reads]!

/-- The state after `m.Load(_)` in replay mode. -/
def RState.load (st : RState) : RState :=
  { st with
    ws := applyLog st.la st.lv st.ws (uint.nat st.applied) (uint.nat st.target - uint.nat st.applied)
    applied := st.target
    reads := st.reads + 1 }

/-- When `m.Load` replays the logged stores, they stay within the words, and
the schedule is long enough. -/
def RState.LoadOk (st : RState) : Prop :=
  uint.nat st.reads < st.sched.length ∧
  uint.nat st.applied ≤ uint.nat st.target ∧
  uint.nat st.target ≤ st.la.length ∧ st.la.length = st.lv.length ∧
  ∀ x ∈ st.la, uint.nat x < st.ws.length

theorem Mem.wp_Load_r (m : Loc) (st : RState) (a : w64) :
    {{ (ownR m st ∗ ⌜st.LoadOk ∧ uint.nat a < st.ws.length⌝ : IProp GF) }}
      (App (Val (m @!! go.GoType.PointerType Mem.ty @!! go!"Load")) (Val #a))
    {{ RET #(st.load.ws[uint.nat a]!); (ownR m st.load : IProp GF) }} := by
  wp_start as ⟨H, %Hok⟩
  obtain ⟨⟨hr, hle, htl, hlv, haddr⟩, ha⟩ := Hok
  iNamed H
  unfold rMem
  ihave %Hwl := ownSlice_len _ _ _ $$ Hws
  ihave %Hal := ownSlice_len _ _ _ $$ Hla
  ihave %Hvl := ownSlice_len _ _ _ $$ Hlv
  ihave %Hsl := ownSlice_len _ _ _ $$ Hs
  wp_auto
  have hnot : ¬ (uint.Z ssl.len ≤ uint.Z st.reads) := by word
  simp only [hnot, decide_false]
  wp_auto
  have hb : 0 ≤ sint.Z st.reads ∧ sint.Z st.reads < sint.Z ssl.len := by word
  simp only [hb, and_self, ↓reduceIte]
  have er : (sint.Z st.reads).toNat = uint.nat st.reads := by word
  wp_apply wp_load_slice_index ssl (sint.Z st.reads) st.sched _ st.target hb.1 $$ [Hs] with Hs
  · iframe; ipureintro; rw [er]; unfold RState.target
    simp only [getElem!_pos st.sched (uint.nat st.reads) hr, List.getElem?_eq_getElem hr]
  ihave HI : (∃ j : w64,
      "Hm" ∷ (m ↦ rMem wsl rla rlv wla wlv ssl j st.reads : IProp GF) ∗
      "Hws" ∷ wsl ↦* applyLog st.la st.lv st.ws (uint.nat st.applied) (uint.nat j - uint.nat st.applied) ∗
      "%Hj" ∷ ⌜uint.nat st.applied ≤ uint.nat j ∧ uint.nat j ≤ uint.nat st.target⌝ : IProp GF) $$ [Hm Hws]
  · iexists st.applied
    unfold rMem
    simp only [Nat.sub_self, applyLog]
    iframe
    ipureintro; omega
  wp_for HI
  unfold rMem
  wp_if_destruct
  · -- one logged store: words[srcAddr[j]] = srcVal[j]; applied++
    have hjl : uint.nat j < st.la.length := by word
    have hjv : uint.nat j < st.lv.length := by omega
    have ej : (sint.Z j).toNat = uint.nat j := by word
    have hbv : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z wlv.len := by word
    simp only [hbv, and_self, ↓reduceIte]
    wp_apply wp_load_slice_index wlv (sint.Z j) st.lv _ (st.lv[uint.nat j]!) hbv.1 $$ [Hlv] with Hlv
    · iframe; ipureintro; rw [ej]
      simp only [getElem!_pos st.lv (uint.nat j) hjv, List.getElem?_eq_getElem hjv]
    have hba : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z wla.len := by word
    simp only [hba, and_self, ↓reduceIte]
    wp_apply wp_load_slice_index wla (sint.Z j) st.la _ (st.la[uint.nat j]!) hba.1 $$ [Hla] with Hla
    · iframe; ipureintro; rw [ej]
      simp only [getElem!_pos st.la (uint.nat j) hjl, List.getElem?_eq_getElem hjl]
    have hin : uint.nat st.la[uint.nat j]! < st.ws.length := by
      apply haddr
      rw [getElem!_pos st.la (uint.nat j) hjl]
      exact List.getElem_mem hjl
    have hlenA := applyLog_length st.la st.lv st.ws (uint.nat st.applied) (uint.nat j - uint.nat st.applied)
    have hbw : 0 ≤ sint.Z st.la[uint.nat j]! ∧ sint.Z st.la[uint.nat j]! < sint.Z wsl.len := by word
    simp only [hbw, and_self, ↓reduceIte]
    wp_apply wp_store_slice_index wsl (sint.Z st.la[uint.nat j]!) _ (st.lv[uint.nat j]!) $$ [Hws] with Hws
    · iframe; ipureintro; word
    wp_for_post
    have hj1 : uint.nat (j + W64 1) = uint.nat j + 1 := by word
    have ek : uint.nat j - uint.nat st.applied + 1 = uint.nat (j + W64 1) - uint.nat st.applied := by
      omega
    have ea : (sint.Z st.la[uint.nat j]!).toNat = uint.nat st.la[uint.nat j]! := by word
    have hstep : applyLog st.la st.lv st.ws (uint.nat st.applied)
          (uint.nat (j + W64 1) - uint.nat st.applied) =
        (applyLog st.la st.lv st.ws (uint.nat st.applied) (uint.nat j - uint.nat st.applied)).set
          (uint.nat st.la[uint.nat j]!) st.lv[uint.nat j]! := by
      rw [← ek, applyLog_succ, show uint.nat st.applied + (uint.nat j - uint.nat st.applied) = uint.nat j by omega]
    iframe
    iexists (j + W64 1)
    dsimp only
    rw [hstep, ea]
    iframe
    ipureintro; constructor <;> word
  · have hjt : j = st.target := by word
    subst hjt
    have hlenA := applyLog_length st.la st.lv st.ws (uint.nat st.applied) (uint.nat st.target - uint.nat st.applied)
    have ha' : uint.nat a < (applyLog st.la st.lv st.ws (uint.nat st.applied)
        (uint.nat st.target - uint.nat st.applied)).length := by omega
    have hb : 0 ≤ sint.Z a ∧ sint.Z a < sint.Z wsl.len := by word
    have ea : (sint.Z a).toNat = uint.nat a := by word
    simp only [hb, and_self, ↓reduceIte]
    wp_apply wp_load_slice_index wsl (sint.Z a) _ _ ((applyLog st.la st.lv st.ws (uint.nat st.applied)
        (uint.nat st.target - uint.nat st.applied))[uint.nat a]!) hb.1 $$ [Hws] with Hws
    · iframe; ipureintro; rw [ea]
      simp [ha']
    wp_auto
    simp only [RState.load]
    iapply HΦ
    unfold ownR rMem
    iexists wsl, rla, rlv, wla, wlv, ssl
    dsimp only
    iframe

theorem wp_NewReplayMem (wsl ssl : GoSlice) (ws sched : List w64) (w : Loc) (wst : WState) :
    {{ (wsl ↦* ws ∗ ssl ↦* sched ∗ ownW w wst : IProp GF) }}
      (App (App (App (Val (@! NewReplayMem)) (Val #wsl)) (Val #w)) (Val #ssl))
    {{ (m : Loc), RET #m;
        (ownR m ⟨ws, wst.la, wst.lv, sched, W64 0, W64 0⟩ : IProp GF) }} := by
  wp_start as ⟨Hws, Hs, Hw⟩
  unfold ownW
  icases Hw with ⟨%wwsl, %wla, %wlv, Hwm, Hwws, Hwla, Hwlv, %Hwlen⟩
  wp_auto
  wp_apply wp_NewMem $$ [$Hws] as %m Hm
  unfold ownW
  icases Hm with ⟨%rwsl, %rla, %rlv, Hm, Hws, -, -, %Hrlen⟩
  unfold wMem
  wp_auto
  iapply HΦ
  unfold ownR rMem
  iexists rwsl, rla, rlv, wla, wlv, ssl
  dsimp only
  iframe

/-! ### The specs in the form the concrete run uses

Results are equations, so that `simp` can compute the concrete new state. -/

theorem Mem.wp_Store_w' (m : Loc) (st : WState) (a v : w64) :
    {{ (ownW m st ∗ ⌜uint.nat a < st.ws.length ∧ uint.nat st.n < 64⌝ : IProp GF) }}
      (App (App (Val (m @!! go.GoType.PointerType Mem.ty @!! go!"Store")) (Val #a)) (Val #v))
    {{ (st' : WState), RET #(); (⌜st' = st.store a v⌝ ∗ ownW m st' : IProp GF) }} := by
  iintro %Φ ⟨H, %h⟩ HΦ
  wp_apply Mem.wp_Store_w m st a v h.1 h.2 $$ [$H] as H
  iapply HΦ
  iframe
  ipureintro; rfl

theorem Mem.wp_Load_w' (m : Loc) (st : WState) (a : w64) :
    {{ (ownW m st ∗ ⌜uint.nat a < st.ws.length⌝ : IProp GF) }}
      (App (Val (m @!! go.GoType.PointerType Mem.ty @!! go!"Load")) (Val #a))
    {{ (x : w64), RET #x; (⌜x = st.ws[uint.nat a]!⌝ ∗ ownW m st : IProp GF) }} := by
  iintro %Φ ⟨H, %h⟩ HΦ
  wp_apply Mem.wp_Load_w m st a h $$ [$H] as H
  iapply HΦ
  iframe
  ipureintro; rfl

theorem Mem.wp_Load_r' (m : Loc) (st : RState) (a : w64) :
    {{ (ownR m st ∗ ⌜st.LoadOk ∧ uint.nat a < st.ws.length⌝ : IProp GF) }}
      (App (Val (m @!! go.GoType.PointerType Mem.ty @!! go!"Load")) (Val #a))
    {{ (x : w64) (st' : RState), RET #x;
        (⌜x = st.load.ws[uint.nat a]! ∧ st' = st.load⌝ ∗ ownR m st' : IProp GF) }} := by
  iintro %Φ ⟨H, %h⟩ HΦ
  wp_apply Mem.wp_Load_r m st a $$ [$H] as H
  · ipureintro; exact h
  iapply HΦ
  iframe
  ipureintro; exact ⟨rfl, rfl⟩

/-! ### Running the concrete schedule -/

/-- Side conditions about concrete states. -/
macro "fb_side" : tactic =>
  `(tactic| first | (simp; done) | (simp [RState.LoadOk, RState.target]; done) | decide)

/-- The side condition of a replaying load. -/
macro "fb_side_r" : tactic => `(tactic| (
  simp only [RState.LoadOk, RState.target]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp))

set_option hygiene false in
/-- `m.Store(a, v)` on the writer `Hw`; the new state is computed. -/
macro "fb_store" : tactic => `(tactic| (
  wp_apply Mem.wp_Store_w' $$ [Hw] as %st' ⟨%Hst, Hw⟩
  (iframe; ipureintro; fb_side)
  simp only [WState.store] at Hst
  simp at Hst
  subst Hst))

set_option hygiene false in
/-- `m.Load(a)` on the writer `Hw`. -/
macro "fb_load_w" : tactic => `(tactic| (
  wp_apply Mem.wp_Load_w' $$ [Hw] as %x ⟨%Hx, Hw⟩
  (iframe; ipureintro; fb_side)
  simp at Hx
  subst Hx))

set_option hygiene false in
/-- `m.Load(a)` on the replaying reader `Hr`; the replayed state is computed. -/
macro "fb_load_r" : tactic => `(tactic| (
  wp_apply Mem.wp_Load_r' $$ [Hr] as %x %st' ⟨%Hx, Hr⟩
  (iframe; ipureintro; fb_side_r)
  obtain ⟨Hx1, Hx2⟩ := Hx
  simp only [RState.load, RState.target] at Hx1 Hx2
  simp [applyLog] at Hx1 Hx2
  subst Hx1
  subst Hx2))

set_option hygiene false in
/-- Unfold one iteration of the loop at the head of the goal. -/
macro "fb_loop" : tactic => `(tactic| (
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply wp_for_unfold _ _ _ _ _ _ ?hc ?hb ?hp
  case hc => rfl
  case hb => rfl
  case hp => rfl))

theorem fb_dec_tt : decide ((#true : val) = #true) = true := by simp
theorem fb_dec_ft : decide ((#false : val) = #true) = false := by
  simp only [decide_eq_false_iff_not]
  exact fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
theorem fb_dec_ff : decide ((#false : val) = #false) = true := by simp

/-- Evaluate the loop rule's tests on the (concrete) loop condition. -/
macro "fb_vdec" : tactic =>
  `(tactic| simp only [fb_dec_tt, fb_dec_ft, fb_dec_ff, _root_.decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte])

set_option hygiene false in
/-- Split a concrete `if:`, closing the branch whose condition is false. -/
macro "fb_if" : tactic => `(tactic| (
  wp_if_destruct <;> try (first | (exfalso; revert Hif; decide) | (exfalso; simp at Hif; done))))

/-- The end of a loop iteration: run the post statement, then the loop again. -/
macro "fb_post" : tactic => `(tactic| (
  wp_for_post_core <;> try wp_auto))

/-- Run the concrete program: Mem operations through their specs, loops by
unfolding, `if`s by evaluating the condition, other calls by unfolding. -/
macro "fb_run" : tactic =>
  `(tactic| repeat (first
    | fb_store | fb_load_w | fb_load_r
    | fb_loop | fb_post | fb_vdec | fb_if
    | fb_call | fb_consts | wp_auto | wp_alloc_anon))

set_option maxHeartbeats 40000000 in
/-- `ExposeBug()` returns `true`: the paper's Search(30), interleaved with
Insert(25, 555); Insert(5, 556) as `BadSchedule` says, returns 555. -/
theorem wp_ExposeBug (Φ : val → IProp GF) :
    ⊢ Φ #true -∗ WP (App (Val (@! ExposeBug)) (Val #())) {{ Φ }} := by
  iintro HΦ
  wp_func_call
  wp_call
  -- InitialNode()
  fb_steps
  wp_apply wp_slice_literal (V := w64)
    [0, 0, 3, 10, 110, 20, 120, 30, 130, 0, 0, 0, 0, 0, 0]
  isplitr
  · ipureintro; rfl
  iintro %words0 ⟨Hw0, _⟩
  wp_auto
  -- w := NewMem(InitialNode())
  wp_apply wp_NewMem $$ [$Hw0] as %w Hw
  -- Insert(w, 25, 555); Insert(w, 5, 556)
  fb_run
  -- r := NewReplayMem(InitialNode(), w, BadSchedule())
  wp_apply wp_slice_literal (V := w64)
    [0, 0, 3, 10, 110, 20, 120, 30, 130, 0, 0, 0, 0, 0, 0]
  isplitr
  · ipureintro; rfl
  iintro %words1 ⟨Hw1, _⟩
  fb_run
  wp_apply wp_slice_literal (V := w64) [0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 11, 11, 11]
  isplitr
  · ipureintro; rfl
  iintro %schedsl ⟨Hsched, _⟩
  wp_auto
  wp_apply wp_NewReplayMem $$ [$Hw1 $Hsched $Hw] as %r Hr
  -- v := Search(r, 30); return v == 555
  fb_run
  iexact HΦ

set_option maxHeartbeats 40000000 in
/-- `ExposeMissInsert()` returns `true`: the paper's Search(10), interleaved
with Insert(5, 556) as `MissInsertSchedule` says, reports key 10 absent,
although 10 is in the leaf throughout. -/
theorem wp_ExposeMissInsert (Φ : val → IProp GF) :
    ⊢ Φ #true -∗ WP (App (Val (@! ExposeMissInsert)) (Val #())) {{ Φ }} := by
  iintro HΦ
  wp_func_call
  wp_call
  -- w := NewMem(InitialNode())
  fb_steps
  wp_apply wp_slice_literal (V := w64)
    [0, 0, 3, 10, 110, 20, 120, 30, 130, 0, 0, 0, 0, 0, 0]
  isplitr
  · ipureintro; rfl
  iintro %words0 ⟨Hw0, _⟩
  wp_auto
  wp_apply wp_NewMem $$ [$Hw0] as %w Hw
  -- Insert(w, 5, 556)
  fb_run
  -- r := NewReplayMem(InitialNode(), w, MissInsertSchedule())
  wp_apply wp_slice_literal (V := w64)
    [0, 0, 3, 10, 110, 20, 120, 30, 130, 0, 0, 0, 0, 0, 0]
  isplitr
  · ipureintro; rfl
  iintro %words1 ⟨Hw1, _⟩
  fb_run
  wp_apply wp_slice_literal (V := w64) [0, 8, 8]
  isplitr
  · ipureintro; rfl
  iintro %schedsl ⟨Hsched, _⟩
  wp_auto
  wp_apply wp_NewReplayMem $$ [$Hw1 $Hsched $Hw] as %r Hr
  -- v := Search(r, 10); return v == 0
  fb_run
  iexact HΦ

set_option maxHeartbeats 40000000 in
/-- `ExposeMissDelete()` returns `true`: the paper's Search(30), interleaved
with DeleteCntFirst(10) as `MissDeleteSchedule` says, reports key 30 absent,
although 30 is in the leaf throughout. -/
theorem wp_ExposeMissDelete (Φ : val → IProp GF) :
    ⊢ Φ #true -∗ WP (App (Val (@! ExposeMissDelete)) (Val #())) {{ Φ }} := by
  iintro HΦ
  wp_func_call
  wp_call
  -- w := NewMem(InitialNode())
  fb_steps
  wp_apply wp_slice_literal (V := w64)
    [0, 0, 3, 10, 110, 20, 120, 30, 130, 0, 0, 0, 0, 0, 0]
  isplitr
  · ipureintro; rfl
  iintro %words0 ⟨Hw0, _⟩
  wp_auto
  wp_apply wp_NewMem $$ [$Hw0] as %w Hw
  -- DeleteCntFirst(w, 10)
  fb_run
  -- r := NewReplayMem(InitialNode(), w, MissDeleteSchedule())
  wp_apply wp_slice_literal (V := w64)
    [0, 0, 3, 10, 110, 20, 120, 30, 130, 0, 0, 0, 0, 0, 0]
  isplitr
  · ipureintro; rfl
  iintro %words1 ⟨Hw1, _⟩
  fb_run
  wp_apply wp_slice_literal (V := w64) [1, 2, 2, 2, 2]
  isplitr
  · ipureintro; rfl
  iintro %schedsl ⟨Hsched, _⟩
  wp_auto
  wp_apply wp_NewReplayMem $$ [$Hw1 $Hsched $Hw] as %r Hr
  -- v := Search(r, 30); return v == 0
  fb_run
  iexact HΦ

end proof

end fastbug.fastbug

-- Expected for each: [propext, Classical.choice, Quot.sound] (no sorryAx).
#print axioms fastbug.fastbug.wp_ExposeBug
#print axioms fastbug.fastbug.wp_ExposeMissInsert
#print axioms fastbug.fastbug.wp_ExposeMissDelete

end Perennial
