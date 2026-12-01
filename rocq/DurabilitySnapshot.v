(** Concrete old-or-new checks for prefixes of the original FAST insert.
    The local store counterexample starts after the right shift. *)
From New.golang Require Import theory.
From iris.base_logic.lib Require Import ghost_var.
From Perennial.algebra Require Import na_heap.
From Perennial.goose_lang Require Import recovery_adequacy.
From Perennial.program_logic Require Import crash_adequacy recovery_adequacy.
From Demo Require fast fast_bugfree.
Require Import FastSpec.
Require Durability.
Module Original := Demo.fast.fast.
Module Image := Demo.fast_bugfree.fast.

(* Unfinished metadata preservation proofs for SearchDirFlag and Cnt.
Section MetadataPreservation.
Context {before after : FastSpec.State}.

Definition image_set_direction (image : node_image) (direction : w64) : node_image :=
  let node := image.(image_node) in
  {| image_node := Image.Node.mk node.(Image.Node.LeftmostPtr') node.(Image.Node.Lock')
       node.(Image.Node.SiblingPtr') node.(Image.Node.Records') node.(Image.Node.Cnt')
       node.(Image.Node.NodeCapacity') direction;
     image_records := image.(image_records) |}.

Definition image_set_count (image : node_image) (count : w64) : node_image :=
  let node := image.(image_node) in
  {| image_node := Image.Node.mk node.(Image.Node.LeftmostPtr') node.(Image.Node.Lock')
       node.(Image.Node.SiblingPtr') node.(Image.Node.Records') count
       node.(Image.Node.NodeCapacity') node.(Image.Node.SearchDirFlag');
     image_records := image.(image_records) |}.

Lemma recoverable_node_image_set_direction image direction :
  recoverable_node_image before image.(image_node) image.(image_records) ->
  recoverable_node_image before (image_set_direction image direction).(image_node)
    (image_set_direction image direction).(image_records).
Proof.
  intros (Hwf & Hsib & Hcapacity & Hlen & Hpairs & entries & sentinel & unused &
    Hsplit & Hsentinel & Hnonnull & Hnodup).
  unfold recoverable_node_image; simpl.
  repeat split; assumption.
Qed.

Lemma recoverable_node_image_set_count image count :
  recoverable_node_image before image.(image_node) image.(image_records) ->
  recoverable_node_image before (image_set_count image count).(image_node)
    (image_set_count image count).(image_records).
Proof.
  intros (Hwf & Hsib & Hcapacity & Hlen & Hpairs & entries & sentinel & unused &
    Hsplit & Hsentinel & Hnonnull & Hnodup).
  unfold recoverable_node_image; simpl.
  repeat split; assumption.
Qed.

Lemma crash_image_old_or_new_set_direction image direction :
  crash_image_old_or_new before after image.(image_node) image.(image_records) ->
  crash_image_old_or_new before after (image_set_direction image direction).(image_node)
    (image_set_direction image direction).(image_records).
Proof.
  intros [Hold | Hafter]; [left | right];
    eapply recoverable_node_image_set_direction; eassumption.
Qed.

Lemma crash_image_old_or_new_set_count image count :
  crash_image_old_or_new before after image.(image_node) image.(image_records) ->
  crash_image_old_or_new before after (image_set_count image count).(image_node)
    (image_set_count image count).(image_records).
Proof.
  intros [Hold | Hafter]; [left | right];
    eapply recoverable_node_image_set_count; eassumption.
Qed.
End MetadataPreservation.
*)

Section FrontInsert.
Context `{hG : heapGS Σ, !ffi_semantics _ _}.
Context {sem : go.Semantics} {original_sem : Original.Assumptions}.
Collection SnapshotSemantics := sem + original_sem.
Local Set Default Proof Using "SnapshotSemantics".

(* Extract the first slot-zero store with its operand evaluation from the
   generated body. Its continuation starts at the next fence. *)
Definition front_insert_store : lang.goose_lang.expr :=
  ltac:(let body := eval unfold Original.FASTInsertⁱᵐᵖˡ in Original.FASTInsertⁱᵐᵖˡ in
        match body with
        | context[App (Rec BAnon ?binder ?tail) ?rhs] =>
          lazymatch rhs with
          | context["LeftmostPtr"%go] =>
            lazymatch tail with
            | App (App (Val exception_seq) ?continuation) (App (Val do_execute) ?assignment) =>
              exact (let: "$r0" := rhs in assignment)%E
            end
          end
        end).

Local Lemma front_insert_store_is_slot_zero :
  front_insert_store =
  (let: "$r0" :=
      (![go.PointerType go.byte] (StructFieldRef Original.Node "LeftmostPtr"
        (![go.PointerType Original.Node] "node"))) in
    ((StructFieldRef Original.Record "Ptr"
      (IndexRef (go.SliceType Original.Record)
        (![go.SliceType Original.Record] (StructFieldRef Original.Node "Records"
          (![go.PointerType Original.Node] "node")), #(W64 0)))) <-[go.PointerType go.byte] "$r0"))%E.
Proof. reflexivity. Qed.

Lemma wp_front_insert_store parameter addr slots (ptr : loc) :
  (0 < sint.Z slots.(slice.len))%Z ->
  {{{ parameter ↦ addr ∗ addr.[Original.Node.t, "LeftmostPtr"] ↦ null ∗
      addr.[Original.Node.t, "Records"] ↦ slots ∗
      (slice_index_ref Original.Record.t 0 slots).[Original.Record.t, "Ptr"] ↦ ptr }}}
    subst "node" (#parameter)%V front_insert_store
  {{{ RET #(); parameter ↦ addr ∗ addr.[Original.Node.t, "LeftmostPtr"] ↦ null ∗
      addr.[Original.Node.t, "Records"] ↦ slots ∗
      (slice_index_ref Original.Record.t 0 slots).[Original.Record.t, "Ptr"] ↦ null }}}.
Proof.
  intros Hlen. iIntros (Φ) "(Hparameter & Hleft & Hrecords & Hslot) HΦ".
  rewrite front_insert_store_is_slot_zero. cbn.
  wp_auto.
  rewrite decide_True; last word.
  wp_auto.
  iApply "HΦ". iFrame.
Qed.
(* The decoder uses the shared FastSpec record values. The assertion uses
   the corresponding key and pointer fields of the original Goose records. *)
Local Definition owns_snapshot_records slots (records : list Image.Record.t) : iProp Σ :=
  [∗ list] i ↦ r ∈ records,
    (slice_index_ref Original.Record.t (Z.of_nat i) slots).[Original.Record.t, "Key"] ↦ r.(Image.Record.Key') ∗
    (slice_index_ref Original.Record.t (Z.of_nat i) slots).[Original.Record.t, "Ptr"] ↦ r.(Image.Record.Ptr').

Local Definition front_records (ptr first_ptr : loc) : list Image.Record.t :=
  [Image.Record.mk (W64 40) first_ptr; Image.Record.mk (W64 40) ptr; Image.Record.mk (W64 0) null].

Definition front_insert_image slots ptr first_ptr : node_image :=
  {| image_node := Image.Node.mk null (zero_val code.sync.sync.Mutex.t) null
                     slots (W64 1) (W64 2) (W64 0);
     image_records := front_records ptr first_ptr |}.

Lemma front_insert_image_invalid slots ptr before after :
  before.(node_valid_pairs) = [(W64 40, ptr)] ->
  after.(node_valid_pairs) ≠ [] ->
  ¬ Durability.crash_image_old_or_new before after
      (front_insert_image slots ptr null).(image_node)
      (front_insert_image slots ptr null).(image_records).
Proof using Type.
  intros Hold Hnew Hsafe.
  assert (Hdecode : valid_pairs null (front_records ptr null) = []).
  { apply valid_pairs_both_pointers_nil_stops. }
  destruct Hsafe as [Hbefore | Hafter].
  - destruct Hbefore as (_ & _ & _ & _ & Hcontents & _).
    change (valid_pairs null (front_records ptr null) = before.(node_valid_pairs)) in Hcontents.
    rewrite Hdecode Hold in Hcontents. discriminate.
  - destruct Hafter as (_ & _ & _ & _ & Hcontents & _).
    change (valid_pairs null (front_records ptr null) = after.(node_valid_pairs)) in Hcontents.
    apply Hnew. symmetry. rewrite <- Hcontents. exact Hdecode.
Qed.

(** The exact generated store leaves a local image that fails old-or-new. *)
Lemma wp_front_insert_exposes_invalid_snapshot parameter addr slots ptr before after :
  (sint.Z slots.(slice.len) = 3)%Z ->
  before.(node_valid_pairs) = [(W64 40, ptr)] ->
  after.(node_valid_pairs) ≠ [] ->
  {{{ parameter ↦ addr ∗ addr.[Original.Node.t, "LeftmostPtr"] ↦ null ∗
      addr.[Original.Node.t, "Records"] ↦ slots ∗
      addr.[Original.Node.t, "SiblingPtr"] ↦ null ∗
      addr.[Original.Node.t, "Cnt"] ↦ (W64 1) ∗
      addr.[Original.Node.t, "NodeCapacity"] ↦ (W64 2) ∗
      addr.[Original.Node.t, "SearchDirFlag"] ↦ (W64 0) ∗
      owns_snapshot_records slots (front_records ptr ptr) }}}
    subst "node" (#parameter)%V front_insert_store
  {{{ RET #(); parameter ↦ addr ∗ addr.[Original.Node.t, "LeftmostPtr"] ↦ null ∗
      addr.[Original.Node.t, "Records"] ↦ slots ∗
      addr.[Original.Node.t, "SiblingPtr"] ↦ null ∗
      addr.[Original.Node.t, "Cnt"] ↦ (W64 1) ∗
      addr.[Original.Node.t, "NodeCapacity"] ↦ (W64 2) ∗
      addr.[Original.Node.t, "SearchDirFlag"] ↦ (W64 0) ∗
      owns_snapshot_records slots (front_insert_image slots ptr null).(image_records) ∗
      ⌜¬ Durability.crash_image_old_or_new before after
           (front_insert_image slots ptr null).(image_node)
           (front_insert_image slots ptr null).(image_records)⌝ }}}.
Proof.
  intros Hlen Hold Hnew. iIntros (Φ) "(Hparameter & Hleft & Hrecords & Hsibling & Hcount & Hcapacity & Hdirection & Hslots) HΦ".
  iEval (unfold owns_snapshot_records, front_records; simpl) in "Hslots".
  iDestruct "Hslots" as "((Hkey & Hslot) & Hrest)".
  wp_apply (wp_front_insert_store with "[$Hparameter $Hleft $Hrecords $Hslot]"); first lia.
  iIntros "(Hparameter & Hleft & Hrecords & Hslot)". iApply "HΦ".
  iFrame "Hparameter Hleft Hrecords Hsibling Hcount Hcapacity Hdirection".
  iSplitL "Hkey Hslot Hrest".
  { unfold owns_snapshot_records, front_insert_image, front_records. simpl. iFrame. }
  iPureIntro. by apply front_insert_image_invalid.
Qed.
End FrontInsert.

(** The local decoder checks used by the right-shift loop. The existing
    prefix is unchanged, and the suffix begins with the records shown. *)
Lemma insert_copy_pointer_at_sentinel left key ptr stale sentinel tail :
  ptr ≠ null ->
  sentinel.(Image.Record.Ptr') = null ->
  valid_pairs left (Image.Record.mk key ptr :: Image.Record.mk stale ptr :: sentinel :: tail) =
  valid_pairs left (Image.Record.mk key ptr :: Image.Record.mk stale null :: sentinel :: tail).
Proof.
  intros Hptr Hsentinel.
  cbn [valid_pairs Image.Record.Ptr' Image.Record.Key'].
  repeat case_decide; congruence.
Qed.

Lemma insert_move_duplicate_left left key ptr copied_key dst_key next_ptr tail :
  ptr ≠ null -> next_ptr ≠ null -> ptr ≠ next_ptr ->
  valid_pairs left (Image.Record.mk key ptr :: Image.Record.mk dst_key ptr ::
                     Image.Record.mk copied_key next_ptr :: tail) =
  valid_pairs left (Image.Record.mk key ptr :: Image.Record.mk copied_key next_ptr ::
                     Image.Record.mk copied_key next_ptr :: tail).
Proof.
  intros Hptr Hnext Hdistinct.
  cbn [valid_pairs Image.Record.Ptr' Image.Record.Key'].
  repeat case_decide; congruence.
Qed.

Lemma insert_write_masked_key ptr old_key new_key tail :
  ptr ≠ null ->
  valid_pairs ptr (Image.Record.mk new_key ptr :: tail) =
  valid_pairs ptr (Image.Record.mk old_key ptr :: tail).
Proof.
  intros Hptr. rewrite !valid_pairs_equal_pointers; done.
Qed.

(** A local decoder equality lifts through the unchanged records to its
    left. The last pointer of that prefix is the decoder input at the cut. *)
Lemma valid_pairs_same_suffix_after_prefix left prefix suffix suffix' :
  let at_cut := fold_left (fun _ r => r.(Image.Record.Ptr')) prefix left in
  valid_pairs at_cut suffix = valid_pairs at_cut suffix' ->
  valid_pairs left (prefix ++ suffix) = valid_pairs left (prefix ++ suffix').
Proof.
  cbv zeta. revert left. induction prefix as [|record prefix IH]; intros left Hsuffix.
  - exact Hsuffix.
  - cbn [app valid_pairs fold_left] in *.
    case_decide; first reflexivity.
    rewrite (IH _ Hsuffix). reflexivity.
Qed.

Section GooseProjection.
Context {ext : ffi_syntax} {ffi : ffi_model}.
Context {go_lctx : @GoLocalContext ext} {go_gctx : @GoGlobalContext ext}.
Context {sem : go.Semantics}.

Definition heap_word_at (state : @lang.state ext ffi) (addr : loc) (value : lang.goose_lang.val) : Prop :=
  option_map snd (state.(lang.heap) !! addr) = Some value.

(** Read the data fields of the image from the current Goose heap. The
    mutex representation is handled by the lock proof. *)
Definition insert_image_at (addr : loc) (state : @lang.state ext ffi) (image : node_image) : Prop :=
  let header := image.(image_node) in
  let slots := header.(Image.Node.Records') in
  heap_word_at state addr.[Original.Node.t, "LeftmostPtr"] (#header.(Image.Node.LeftmostPtr'))%V /\
  heap_word_at state addr.[Original.Node.t, "SiblingPtr"] (#header.(Image.Node.SiblingPtr'))%V /\
  heap_word_at state addr.[Original.Node.t, "Records"] (#slots)%V /\
  heap_word_at state addr.[Original.Node.t, "Cnt"] (#header.(Image.Node.Cnt'))%V /\
  heap_word_at state addr.[Original.Node.t, "NodeCapacity"] (#header.(Image.Node.NodeCapacity'))%V /\
  heap_word_at state addr.[Original.Node.t, "SearchDirFlag"] (#header.(Image.Node.SearchDirFlag'))%V /\
  length image.(image_records) = sint.nat slots.(slice.len) /\
  (forall i record, image.(image_records) !! i = Some record ->
    let slot := slice_index_ref Original.Record.t (Z.of_nat i) slots in
    heap_word_at state slot.[Original.Record.t, "Key"] (#record.(Image.Record.Key'))%V /\
    heap_word_at state slot.[Original.Record.t, "Ptr"] (#record.(Image.Record.Ptr'))%V).

Definition insert_state_is_good (addr : loc) (before after : FastSpec.State)
    (state : @lang.state ext ffi) : Prop :=
  exists image, insert_image_at addr state image /\
    Durability.crash_image_old_or_new before after image.(image_node) image.(image_records).

Local Lemma heap_word_at_agree V `{!go.IntoValInj V} state addr (v w : V) :
  heap_word_at state addr (#v)%V -> heap_word_at state addr (#w)%V -> v = w.
Proof.
  rewrite /heap_word_at. intros Hv Hw.
  apply (inj (into_val (V := V))). congruence.
Qed.

(** The projection determines the fields used by old-or-new, even though
    it leaves the mutex representation unspecified. *)
Lemma insert_image_at_old_or_new_agree addr state image other before after :
  insert_image_at addr state image ->
  insert_image_at addr state other ->
  Durability.crash_image_old_or_new before after image.(image_node) image.(image_records) <->
  Durability.crash_image_old_or_new before after other.(image_node) other.(image_records).
Proof.
  intros (Hl & Hs & Hr & _ & Hcap & _ & Hlen & Hrecords)
         (Hl' & Hs' & Hr' & _ & Hcap' & _ & Hlen' & Hrecords').
  pose proof (heap_word_at_agree _ _ _ _ _ Hl Hl') as Hleft.
  pose proof (heap_word_at_agree _ _ _ _ _ Hs Hs') as Hsibling.
  pose proof (heap_word_at_agree _ _ _ _ _ Hcap Hcap') as Hcapacity.
  pose proof (heap_word_at_agree _ _ _ _ _ Hr Hr') as Hslots.
  rewrite <- Hslots in Hlen', Hrecords'.
  assert (Hcontents : image.(image_records) = other.(image_records)).
  {
    eapply list_eq_same_length; [exact Hlen' | exact Hlen |].
    intros i [key ptr] [key' ptr'] _ Hi Hi'.
    destruct (Hrecords _ _ Hi) as [Hkey Hptr].
    destruct (Hrecords' _ _ Hi') as [Hkey' Hptr'].
    f_equal.
    - exact (heap_word_at_agree _ _ _ _ _ Hkey Hkey').
    - exact (heap_word_at_agree _ _ _ _ _ Hptr Hptr').
  }
  by rewrite /Durability.crash_image_old_or_new /recoverable_node_image
    Hleft Hsibling Hcapacity Hcontents.
Qed.

Lemma front_insert_cut_refutes_invariance addr state slots ptr before after :
  before.(node_valid_pairs) = [(W64 40, ptr)] ->
  after.(node_valid_pairs) ≠ [] ->
  insert_image_at addr state (front_insert_image slots ptr null) ->
  ¬ insert_state_is_good addr before after state.
Proof.
  intros Hold Hnew Hbad (image & Himage & Hgood).
  refine (front_insert_image_invalid slots ptr before after Hold Hnew _).
  exact (proj1 (insert_image_at_old_or_new_agree _ _ _ _ _ _ Himage Hbad) Hgood).
Qed.

End GooseProjection.

Section GooseSnapshots.
Context `{hG : heapGS Σ, !ffi_semantics _ _}.
Context {sem : go.Semantics}.

(** Include both lock modes so the observer also works between the
    preparation and completion of a non-atomic Goose store. *)
Definition owns_insert_word (addr : loc) (value : lang.goose_lang.val) : iProp Σ :=
  (∃ mode, na_heap_pointsto_st mode addr (DfracOwn 1) value)%I.

(** Like Cerise's heap inclusion check, validate each owned word against the
    authoritative heap at the observed configuration. *)
Local Lemma heap_word_at_owned state addr value :
  na_heap_ctx tls state.(lang.heap) -∗ owns_insert_word addr value -∗
  ⌜heap_word_at state addr value⌝.
Proof.
  iIntros "Hheap Hword". iDestruct "Hword" as (mode) "Hword".
  destruct mode.
  - iDestruct (na_heap_write_lookup with "Hheap Hword") as %(lk & Hlookup & _).
    iPureIntro. by rewrite /heap_word_at Hlookup.
  - iDestruct (na_heap_read' with "Hheap Hword") as %(lk & n' & Hlookup & _).
    iPureIntro. by rewrite /heap_word_at Hlookup.
Qed.

Inductive insert_word_id :=
| LeftmostPtrWord | SiblingPtrWord | RecordsWord | CntWord
| NodeCapacityWord | SearchDirFlagWord
| RecordKeyWord (index : nat) | RecordPtrWord (index : nat).

Local Instance insert_word_id_eqdec : EqDecision insert_word_id.
Proof. solve_decision. Defined.

Definition owns_insert_image_with (word : insert_word_id -> loc -> lang.goose_lang.val -> iProp Σ) (addr : loc) (image : node_image) : iProp Σ :=
  let header := image.(image_node) in
  let slots := header.(Image.Node.Records') in
  (word LeftmostPtrWord addr.[Original.Node.t, "LeftmostPtr"] (#header.(Image.Node.LeftmostPtr')) ∗
   word SiblingPtrWord addr.[Original.Node.t, "SiblingPtr"] (#header.(Image.Node.SiblingPtr')) ∗
   word RecordsWord addr.[Original.Node.t, "Records"] (#slots) ∗
   word CntWord addr.[Original.Node.t, "Cnt"] (#header.(Image.Node.Cnt')) ∗
   word NodeCapacityWord addr.[Original.Node.t, "NodeCapacity"] (#header.(Image.Node.NodeCapacity')) ∗
   word SearchDirFlagWord addr.[Original.Node.t, "SearchDirFlag"] (#header.(Image.Node.SearchDirFlag')) ∗
   ⌜length image.(image_records) = sint.nat slots.(slice.len)⌝ ∗
   [∗ list] i ↦ record ∈ image.(image_records),
     let slot := slice_index_ref Original.Record.t (Z.of_nat i) slots in
     word (RecordKeyWord i) slot.[Original.Record.t, "Key"] (#record.(Image.Record.Key')) ∗
     word (RecordPtrWord i) slot.[Original.Record.t, "Ptr"] (#record.(Image.Record.Ptr')))%I.

Definition owns_insert_image := owns_insert_image_with (fun _ => owns_insert_word).

Lemma owns_insert_image_projects addr state image nt :
  state_interp state nt -∗ owns_insert_image addr image -∗
  ⌜insert_image_at addr state image⌝.
Proof.
  iIntros "(Hheap & _) Himage".
  iEval (unfold owns_insert_image, owns_insert_image_with) in "Himage".
  iDestruct "Himage" as "(Hl & Hs & Hr & Hc & Hcap & Hd & %Hlen & Hslots)".
  iDestruct (heap_word_at_owned with "Hheap Hl") as %?.
  iDestruct (heap_word_at_owned with "Hheap Hs") as %?.
  iDestruct (heap_word_at_owned with "Hheap Hr") as %?.
  iDestruct (heap_word_at_owned with "Hheap Hc") as %?.
  iDestruct (heap_word_at_owned with "Hheap Hcap") as %?.
  iDestruct (heap_word_at_owned with "Hheap Hd") as %?.
  rewrite /insert_image_at. iSplit; first done.
  iSplit; first done. iSplit; first done. iSplit; first done.
  iSplit; first done. iSplit; first done. iSplit; first done.
  iIntros (i record Hlookup).
  iDestruct (big_sepL_lookup with "Hslots") as "[Hkey Hptr]"; first exact Hlookup.
  iDestruct (heap_word_at_owned with "Hheap Hkey") as %?.
  iDestruct (heap_word_at_owned with "Hheap Hptr") as %?.
  done.
Qed.

Lemma owns_insert_image_old_or_new addr before after state image nt :
  Durability.crash_image_old_or_new before after image.(image_node) image.(image_records) ->
  state_interp state nt -∗ owns_insert_image addr image -∗
  ⌜insert_state_is_good addr before after state⌝.
Proof.
  iIntros (Hsafe) "Hstate Himage".
  iDestruct (owns_insert_image_projects with "Hstate Himage") as %Himage.
  iPureIntro. by exists image.
Qed.

Definition insert_image_inv_body addr before after : iProp Σ :=
  (∃ image, owns_insert_image addr image ∗
    ⌜Durability.crash_image_old_or_new before after
        image.(image_node) image.(image_records)⌝)%I.

Lemma insert_image_inv_observe N addr before after state nt :
  inv N (insert_image_inv_body addr before after) -∗ state_interp state nt
    ={⊤,∅}=∗ ⌜insert_state_is_good addr before after state⌝.
Proof.
  iIntros "#Hinv Hstate".
  iInv N as ">Himage" "_".
  iDestruct "Himage" as (image) "[Himage %Hsafe]".
  iDestruct (owns_insert_image_old_or_new with "Hstate Himage") as %Hgood; first exact Hsafe.
  iApply fupd_mask_intro_discard; first set_solver.
  done.
Qed.

Section Writer.
Context `{!ghost_varG Σ (node_image * option (insert_word_id * lock_state))}.

Definition insert_word_in_phase (phase : option (insert_word_id * lock_state)) word l v : iProp Σ :=
  let mode :=
    match phase with
    | Some (selected, mode) => if decide (selected = word) then mode else RSt 0
    | None => RSt 0
    end in
  na_heap_pointsto_st mode l (DfracOwn 1) v.

Definition insert_image_writer_inv_body γ addr before after : iProp Σ :=
  (∃ (image : node_image) (phase : option (insert_word_id * lock_state)),
    ghost_var γ (1/2) (image, phase) ∗
    owns_insert_image_with (insert_word_in_phase phase) addr image ∗
    ⌜Durability.crash_image_old_or_new before after
        image.(image_node) image.(image_records)⌝)%I.

Local Lemma insert_word_forget_phase phase word l v :
  insert_word_in_phase phase word l v -∗ owns_insert_word l v.
Proof. iIntros "Hword". iExists _. iExact "Hword". Qed.

Lemma insert_image_writer_inv_forget γ addr before after :
  insert_image_writer_inv_body γ addr before after -∗ insert_image_inv_body addr before after.
Proof.
  iIntros "H". iDestruct "H" as (image phase) "(_ & Himage & %Hsafe)".
  iExists image. iSplit; last done.
  iEval (unfold owns_insert_image_with) in "Himage".
  iDestruct "Himage" as "(Hl & Hs & Hr & Hc & Hcap & Hd & %Hlen & Hslots)".
  unfold owns_insert_image, owns_insert_image_with.
  iSplitL "Hl"; first (iApply (insert_word_forget_phase with "Hl")).
  iSplitL "Hs"; first (iApply (insert_word_forget_phase with "Hs")).
  iSplitL "Hr"; first (iApply (insert_word_forget_phase with "Hr")).
  iSplitL "Hc"; first (iApply (insert_word_forget_phase with "Hc")).
  iSplitL "Hcap"; first (iApply (insert_word_forget_phase with "Hcap")).
  iSplitL "Hd"; first (iApply (insert_word_forget_phase with "Hd")).
  iSplit; first done.
  iApply (big_sepL_mono with "Hslots"). iIntros (i record _) "[Hkey Hptr]".
  iSplitL "Hkey"; iApply insert_word_forget_phase; iFrame.
Qed.

Lemma insert_image_writer_inv_observe N γ addr before after state nt :
  inv N (insert_image_writer_inv_body γ addr before after) -∗ state_interp state nt
    ={⊤,∅}=∗ ⌜insert_state_is_good addr before after state⌝.
Proof.
  iIntros "#Hinv Hstate".
  iInv "Hinv" as ">Himage" "_".
  iDestruct (insert_image_writer_inv_forget with "Himage") as (image) "[Himage %Hsafe]".
  iDestruct (owns_insert_image_old_or_new with "Hstate Himage") as %Hgood; first exact Hsafe.
  iApply fupd_mask_intro_discard; first set_solver.
  done.
Qed.

Lemma insert_image_writer_inv_alloc N addr before after image :
  Durability.crash_image_old_or_new before after image.(image_node) image.(image_records) ->
  owns_insert_image_with (insert_word_in_phase None) addr image ={⊤}=∗
  ∃ γ, inv N (insert_image_writer_inv_body γ addr before after) ∗ ghost_var γ (1/2) (image, None).
Proof.
  iIntros (Hsafe) "Himage".
  iMod (ghost_var_alloc (image, (None : option (insert_word_id * lock_state)))) as (γ) "Hghost".
  iEval (rewrite -{1}Qp.half_half) in "Hghost".
  iDestruct "Hghost" as "[Hagree Hwriter]".
  iMod (inv_alloc N _ (insert_image_writer_inv_body γ addr before after) with "[Hagree Himage]") as "#Hinv".
  { iNext. iExists image, None. iFrame. done. }
  iModIntro. iExists γ. iFrame "Hinv Hwriter".
Qed.

(** A single writer holds the other half of the image and phase. This
    identifies the invariant's witness on each opening and prevents another
    writer from changing it between the preparation and completion steps. *)
Lemma wp_insert_image_word_store N γ addr before after start updated word l old new
    (rest : iProp Σ) :
  l ≠ null ->
  Durability.crash_image_old_or_new before after start.(image_node) start.(image_records) ->
  Durability.crash_image_old_or_new before after updated.(image_node) updated.(image_records) ->
  (owns_insert_image_with (insert_word_in_phase None) addr start ⊣⊢
     na_heap_pointsto_st (RSt 0) l (DfracOwn 1) old ∗ rest) ->
  (owns_insert_image_with (insert_word_in_phase (Some (word, WSt))) addr start ⊣⊢
     na_heap_pointsto_st WSt l (DfracOwn 1) old ∗ rest) ->
  (owns_insert_image_with (insert_word_in_phase None) addr updated ⊣⊢
     na_heap_pointsto_st (RSt 0) l (DfracOwn 1) new ∗ rest) ->
  {{{ inv N (insert_image_writer_inv_body γ addr before after) ∗
      ghost_var γ (1/2) (start, None) }}}
    #l <- Val new
  {{{ RET #(); ghost_var γ (1/2) (updated, None) }}}.
Proof.
  intros Hnonnull Hstart Hupdated Hidle Hwriting Hdone.
  iIntros (Φ) "(#Hinv & Hwriter) HΦ".
  wp_call.
  wp_bind (PrepareWrite _).
  iInv "Hinv" as ">(%image & %phase & Hagree & Himage & %Hsafe)" "Hclose".
  iDestruct (ghost_var_agree with "Hwriter Hagree") as %[= <- <-].
  iEval (rewrite Hidle) in "Himage".
  iDestruct "Himage" as "[Hword Hrest]".
  wp_apply (wp_prepare_write with "[Hword]").
  { rewrite heap_pointsto_eq /heap_pointsto_def na_heap_pointsto_eq. by iFrame. }
  iIntros "[Hword _]".
  iMod (ghost_var_update_halves (start, Some (word, WSt)) with "Hwriter Hagree") as "[Hwriter Hagree]".
  iMod ("Hclose" with "[Hagree Hword Hrest]") as "_".
  { iNext. iExists start, (Some (word, WSt)). rewrite Hwriting. iFrame. done. }
  iModIntro. wp_pures.
  iInv "Hinv" as ">(%image & %phase & Hagree & Himage & %Hsafe')" "Hclose".
  iDestruct (ghost_var_agree with "Hwriter Hagree") as %[= <- <-].
  iEval (rewrite Hwriting) in "Himage".
  iDestruct "Himage" as "[Hword Hrest]".
  wp_apply (wp_finish_store with "[Hword]").
  { iFrame. iIntros (value) "Hword".
    rewrite heap_pointsto_eq /heap_pointsto_def. by iFrame. }
  iIntros "Hword".
  iEval (rewrite heap_pointsto_eq /heap_pointsto_def na_heap_pointsto_eq) in "Hword".
  iDestruct "Hword" as "[_ Hword]".
  iMod (ghost_var_update_halves (updated, None) with "Hwriter Hagree") as "[Hwriter Hagree]".
  iMod ("Hclose" with "[Hagree Hword Hrest]") as "_".
  { iNext. iExists updated, None. rewrite Hdone. iFrame. done. }
  iModIntro. by iApply "HΦ".
Qed.

#[local] Hint Extern 1 (go.is_predeclared _) => constructor : typeclass_instances.

Local Definition insert_direction_frame addr (start : node_image) : iProp Σ :=
  owns_insert_image_with (fun word l v =>
    match word with
    | SearchDirFlagWord => emp%I
    | _ => insert_word_in_phase None word l v
    end) addr start.

Local Lemma owns_insert_direction_split addr start phase mode :
  (phase = None ∧ mode = RSt 0) ∨ phase = Some (SearchDirFlagWord, mode) ->
  owns_insert_image_with (insert_word_in_phase phase) addr start ⊣⊢
  na_heap_pointsto_st mode addr.[Original.Node.t, "SearchDirFlag"] (DfracOwn 1)
    (#start.(image_node).(Image.Node.SearchDirFlag')) ∗ insert_direction_frame addr start.
Proof.
  intros [[-> ->] | ->];
    rewrite /insert_direction_frame /owns_insert_image_with /insert_word_in_phase /=;
    iSplit;
    [iIntros "(Hl & Hs & Hr & Hc & Hcap & Hd & %Hlen & Hslots)"
    | iIntros "(Hd & Hl & Hs & Hr & Hc & Hcap & _ & %Hlen & Hslots)"
    | iIntros "(Hl & Hs & Hr & Hc & Hcap & Hd & %Hlen & Hslots)"
    | iIntros "(Hd & Hl & Hs & Hr & Hc & Hcap & _ & %Hlen & Hslots)"];
    iFrame; done.
Qed.

Local Definition insert_direction_image (start : node_image) (direction : w64) : node_image :=
  let header := start.(image_node) in
  {| image_node := Image.Node.mk header.(Image.Node.LeftmostPtr') header.(Image.Node.Lock')
       header.(Image.Node.SiblingPtr') header.(Image.Node.Records') header.(Image.Node.Cnt')
       header.(Image.Node.NodeCapacity') direction;
     image_records := start.(image_records) |}.

(** The resolved store instruction in the original FASTInsert.
    The decoder ignores this word, so both endpoints satisfy old-or-new. *)
Local Lemma wp_FASTInsert_direction_store N γ addr before after start direction :
  let l := addr.[Original.Node.t, "SearchDirFlag"] in
  l ≠ null ->
  Durability.crash_image_old_or_new before after start.(image_node) start.(image_records) ->
  {{{ inv N (insert_image_writer_inv_body γ addr before after) ∗
      ghost_var γ (1/2) (start, None) }}}
    GoStore go.uint64 (#l, #direction)%V
  {{{ RET #(); ghost_var γ (1/2) (insert_direction_image start direction, None) }}}.
Proof.
  intros l Hnonnull Hsafe.
  iIntros (Φ) "Hinv HΦ".
  pose proof (go.tagged_steps internal).
  wp_pures.
  wp_apply (wp_insert_image_word_store N γ addr before after start
    (insert_direction_image start direction) SearchDirFlagWord l
    (#start.(image_node).(Image.Node.SearchDirFlag'))%V (#direction)%V
    (insert_direction_frame addr start) with "Hinv");
    [exact Hnonnull | exact Hsafe | exact Hsafe | | | |].
  - apply owns_insert_direction_split. by left.
  - apply owns_insert_direction_split. by right.
  - rewrite (owns_insert_direction_split _ _ None (RSt 0)); last by left.
    reflexivity.
  - iIntros "Hwriter". by iApply "HΦ".
Qed.

(** The generated assignment also loads the old direction. The same writer
    token identifies the image while the load temporarily holds one reader. *)
Local Lemma wp_FASTInsert_direction_load N γ addr before after start :
  let l := addr.[Original.Node.t, "SearchDirFlag"] in
  l ≠ null ->
  {{{ inv N (insert_image_writer_inv_body γ addr before after) ∗
      ghost_var γ (1/2) (start, None) }}}
    ![go.uint64] #l
  {{{ RET #start.(image_node).(Image.Node.SearchDirFlag'); ghost_var γ (1/2) (start, None) }}}.
Proof.
  intros l Hnonnull. iIntros (Φ) "(#Hinv & Hwriter) HΦ".
  pose proof (go.tagged_steps internal).
  wp_pures. wp_call.
  pose proof (owns_insert_direction_split addr start None (RSt 0)
    (or_introl (conj eq_refl eq_refl))) as Hidle.
  set (reading := Some (SearchDirFlagWord, RSt 1)).
  pose proof (owns_insert_direction_split addr start reading (RSt 1)
    (or_intror eq_refl)) as Hreading.
  wp_bind (StartRead _).
  iInv "Hinv" as ">(%image & %phase & Hagree & Himage & %Hsafe)" "Hclose".
  iDestruct (ghost_var_agree with "Hwriter Hagree") as %[= <- <-].
  iEval (rewrite Hidle) in "Himage".
  iDestruct "Himage" as "[Hword Hrest]".
  wp_apply (wp_start_read with "[Hword]").
  { rewrite heap_pointsto_eq /heap_pointsto_def na_heap_pointsto_eq. by iFrame. }
  iIntros "[Hword _]".
  iMod (ghost_var_update_halves (start, reading) with "Hwriter Hagree") as "[Hwriter Hagree]".
  iMod ("Hclose" with "[Hagree Hword Hrest]") as "_".
  { iNext. iExists start, reading. rewrite Hreading. iFrame. done. }
  iModIntro. wp_pures.
  wp_bind (FinishRead _).
  iInv "Hinv" as ">(%image & %phase & Hagree & Himage & %Hsafe')" "Hclose".
  iDestruct (ghost_var_agree with "Hwriter Hagree") as %[= <- <-].
  iEval (rewrite Hreading) in "Himage".
  iDestruct "Himage" as "[Hword Hrest]".
  wp_apply (wp_finish_read with "[Hword]").
  { iFrame. iIntros (value) "Hword".
    rewrite heap_pointsto_eq /heap_pointsto_def. by iFrame. }
  iIntros "Hword".
  iEval (rewrite heap_pointsto_eq /heap_pointsto_def na_heap_pointsto_eq) in "Hword".
  iDestruct "Hword" as "[_ Hword]".
  iMod (ghost_var_update_halves (start, None) with "Hwriter Hagree") as "[Hwriter Hagree]".
  iMod ("Hclose" with "[Hagree Hword Hrest]") as "_".
  { iNext. iExists start, None. rewrite Hidle. iFrame. done. }
  iModIntro. wp_pures. by iApply "HΦ".
Qed.

(* Unfinished proof of the generated direction assignment. The extractor
   fails to match the generated FASTInsert body.
Context {original_sem : Original.Assumptions}.

Definition FASTInsert_direction_assignment : lang.goose_lang.expr :=
  ltac:(let body := eval unfold Original.FASTInsertⁱᵐᵖˡ in Original.FASTInsertⁱᵐᵖˡ in
    lazymatch body with
    | context[(?lhs <-[go.uint64] (?rhs +⟨go.uint64⟩ #(W64 1)))%E] =>
        lazymatch lhs with
        | context["SearchDirFlag"%go] => exact (lhs <-[go.uint64] (rhs +⟨go.uint64⟩ #(W64 1)))%E
        end
    end).

(** Verify the extracted assignment, including its generated operand loads. *)
Lemma wp_FASTInsert_direction_assignment N γ parameter addr before after start :
  addr.[Original.Node.t, "SearchDirFlag"] ≠ null ->
  Durability.crash_image_old_or_new before after start.(image_node) start.(image_records) ->
  {{{ parameter ↦ addr ∗ inv N (insert_image_writer_inv_body γ addr before after) ∗
      ghost_var γ (1/2) (start, None) }}}
    subst "node" (#parameter)%V FASTInsert_direction_assignment
  {{{ RET #(); parameter ↦ addr ∗
      ghost_var γ (1/2) (insert_direction_image start
        (word.add start.(image_node).(Image.Node.SearchDirFlag') (W64 1)), None) }}}.
Proof.
  intros Hnonnull Hsafe. iIntros (Φ) "(Hparameter & #Hinv & Hwriter) HΦ".
  rewrite /FASTInsert_direction_assignment /=.
  wp_auto.
  wp_apply (wp_FASTInsert_direction_load N γ addr before after start Hnonnull
    with "[$Hinv $Hwriter]").
  iIntros "Hwriter". wp_auto.
  wp_apply (wp_FASTInsert_direction_store N γ addr before after start _ Hnonnull Hsafe
    with "[$Hinv $Hwriter]").
  iIntros "Hwriter". iApply "HΦ". iFrame.
Qed.
*)

End Writer.

(** Perennial's recovery adequacy already exposes the invariant on arbitrary
    prefixes via [recv_adequate_inv]. A live prefix is its [Normal] case. *)
Lemma insert_image_invariant_of_recv_adequate
    e restart initial global (post recovered : _ -> _ -> _ -> Prop)
    addr before after threads final global' :
  recv_adequate (CS := goose_crash_lang) NotStuck e restart initial global post recovered
    (fun state _ => insert_state_is_good addr before after state) ->
  rtc erased_step ([e], (initial, global)) (threads, (final, global')) ->
  insert_state_is_good addr before after final.
Proof.
  intros Hadequate Hsteps.
  exact (recv_adequate_inv _ _ _ _ _ _ _ _ Hadequate _ _ _ Normal
    (erased_rsteps_normal restart _ _ Hsteps)).
Qed.

End GooseSnapshots.

(** Apply Cerise's argument to a prefix of the generated insert. The
    initialization premise supplies the Goose interpretations, the call's WP,
    and an observer such as [insert_image_inv_observe] for the target heap.
    A storage model must separately relate this live image to crash outcomes. *)
Lemma FASTInsert_prefix_invariance
    `{ffi_sem : ffi_semantics} `{!ffi_interp ffi}
    {go_gctx : GoGlobalContext} {go_lctx : GoLocalContext} {sem : go.Semantics}
    Σ `{!invGpreS Σ, !crashGpreS Σ}
    (addr : loc) (key : w64) (ptr : loc) before after
    initial global threads final global' :
  let e := (Original.FASTInsertⁱᵐᵖˡ #addr #key #ptr)%E in
  (forall (Hinv : invGS Σ) (Hc : crashGS Σ) events,
    ⊢ |={⊤}=> ∃ (Hg : gooseGlobalGS Σ) (Hl : gooseLocalGS Σ),
      ⌜goose_invGS = Hinv ∧ goose_crashGS = Hc⌝ ∗
      state_interp initial 0 ∗ global_state_interp global 0 1%Qp ∅ events ∗
      WP e @ ⊤ {{ _, True }} ∗
      (state_interp final (pred (length threads)) ={⊤,∅}=∗ ⌜insert_state_is_good addr before after final⌝)) ->
  rtc (erased_step (Λ := goose_lang)) ([e], (initial, global)) (threads, (final, global')) ->
  insert_state_is_good addr before after final.
Proof.
  intros e Hinit (n & events & Hsteps)%erased_steps_nsteps.
  set (f := fun k => (3 ^ (k + 1))%nat).
  set (g := fun k => (10 * (k + 1))%nat).
  eapply (step_fupdN_fresh_soundness (Λ := goose_lang) (Σ := Σ) _ [] 0
    (crash_adequacy.steps_sum f g 0 n) 1 f g).
  intros Hinv Hc. iIntros "HNC".
  iMod (Hinit Hinv Hc events) as (Hg Hl [Hginv Hlocal]) "(Hstate & Hglobal & Hwp & Hobserve)".
  subst Hinv Hc.
  iModIntro.
  iExists (goose_irisGS (G := Hg)), (goose_generationGS (L := Hl)).
  do 4 iExists eq_refl.
  simpl step_fupdN_fresh. iModIntro. iIntros "Hcredits".
  iPoseProof (wp_wpc with "Hwp") as "Hwpc".
  iEval (rewrite lc_split) in "Hcredits".
  iDestruct "Hcredits" as "[Hcredits _]".
  iPoseProof (wptp_strong_adequacy _ _ [] NotStuck n e [] events threads
    initial global 0 1%Qp ∅ final global' Hsteps with
    "Hstate [Hglobal] Hwpc [] HNC Hcredits") as "Hrun".
  { by rewrite app_nil_r. }
  { done. }
  iMod "Hrun". iModIntro.
  iApply (step_fupd2N_wand with "Hrun").
  iIntros "Hrun". iMod "Hrun" as (e' forks ->) "(Hstate & _)".
  simpl. iMod ("Hobserve" with "Hstate") as "$".
  iApply fupd2_mask_intro; set_solver.
Qed.
