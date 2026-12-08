From New.golang Require Import theory. (* use the Goose model of Go and its Iris proof rules *)
From Demo Require fast_bugfree_concurrent_writeatomic fast_bugfree_writeatomic. (* load the concurrent implementation and the write-atomic types used by the specification *)
Require WDFastSpec. (* load the single-node specification used to interpret concurrent images *)

Module ConcurrentFast := Demo.fast_bugfree_concurrent_writeatomic.fast. (* use the generated FAST implementation with atomic reader and writer accesses *)
Module DurabilityFast := Demo.fast_bugfree_writeatomic.fast. (* use the generated write-atomic types required by the durability specification *)

Record reader_image := { (* bundle the concurrent node header and record slots into one image *)
  reader_header : ConcurrentFast.Node.t; (* store the concrete header from the concurrent implementation *)
  reader_records : list ConcurrentFast.Record.t; (* store the physical records in slice order *)
}.

(** the two generated packages use distinct record types with the same fields.
    The image projection makes the concurrent records usable with the existing single-node specification *)
Definition durability_record (record : ConcurrentFast.Record.t) : DurabilityFast.Record.t := (* copy a concurrent record's fields into the corresponding durability record type *)
  DurabilityFast.Record.mk record.(ConcurrentFast.Record.Key')
    record.(ConcurrentFast.Record.Ptr').

Definition durability_header (header : ConcurrentFast.Node.t) : DurabilityFast.Node.t := (* copy a concurrent node header into the corresponding durability header type *)
  DurabilityFast.Node.mk header.(ConcurrentFast.Node.LeftmostPtr')
    header.(ConcurrentFast.Node.Lock') header.(ConcurrentFast.Node.SiblingPtr')
    header.(ConcurrentFast.Node.Records') header.(ConcurrentFast.Node.Cnt')
    header.(ConcurrentFast.Node.NodeCapacity') header.(ConcurrentFast.Node.SearchDirFlag').

Definition reader_image_represents (state : WDFastSpec.State) (image : reader_image) : Prop := (* check that the concurrent image represents the abstract state using the durability decoder *)
  WDFastSpec.recoverable_node_image state (durability_header image.(reader_header))
    (map durability_record image.(reader_records)).

Definition read_key (image : reader_image) (index : nat) : option w64 := (* read a slot's key from the image if the slot exists *)
  option_map ConcurrentFast.Record.Key' (nth_error image.(reader_records) index).

Definition read_right_ptr (image : reader_image) (index : nat) : option loc := (* read a slot's right pointer from the image if the slot exists *)
  option_map ConcurrentFast.Record.Ptr' (nth_error image.(reader_records) index).

Definition read_left_ptr (image : reader_image) (index : nat) : option loc := (* read the leftmost pointer at index zero and the preceding slot's pointer at later indices *)
  match index with
  | O => Some image.(reader_header).(ConcurrentFast.Node.LeftmostPtr')
  | S previous => read_right_ptr image previous
  end.

(** in this variant the nil-slot branch writes the key before installing a
    non-nil pointer. An occupied slot thus participates in key order even
    when masking hides its binding. Nil slots can contain stale keys and
    remain outside the forward scan's occupied prefix *)
Definition occupied_slot (image : reader_image) (index : nat) : Prop := (* a slot is occupied when its right pointer exists and is non-nil *)
  exists ptr, read_right_ptr image index = Some ptr /\ ptr ≠ null.

Definition masked_slot (image : reader_image) (index : nat) : Prop := (* a slot is masked when both neighboring pointers are equal and non-nil *)
  exists ptr, ptr ≠ null /\
    read_left_ptr image index = Some ptr /\ read_right_ptr image index = Some ptr.

Definition visible_binding (image : reader_image) (index : nat) (key : w64) (ptr : loc) : Prop := (* a slot exposes a key and pointer when its right pointer is non-nil and differs from its left pointer *)
  exists left, read_key image index = Some key /\
    read_right_ptr image index = Some ptr /\ ptr ≠ null /\
    read_left_ptr image index = Some left /\ left ≠ ptr.

Record reader_view_wf (state : WDFastSpec.State) (image : reader_image) : Prop := { (* require agreement with the abstract state, a non-nil marker, a nil suffix, and ordered occupied keys *)
  reader_view_represents : reader_image_represents state image; (* the concrete image decodes to the stated abstract contents *)
  reader_view_marker : image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') ≠ null; (* the leftmost pointer is reserved as a non-nil marker *)
  reader_view_nil_suffix : forall i j ptr, (i <= j)%nat -> (* after the first nil pointer, every remaining slot with a pointer has a nil pointer *)
    read_right_ptr image i = Some null -> read_right_ptr image j = Some ptr -> ptr = null;
  reader_view_keys_ordered : forall i j ki kj, (i < j)%nat -> (* keys at occupied indices are in nondecreasing unsigned order *)
    occupied_slot image i -> occupied_slot image j ->
    read_key image i = Some ki -> read_key image j = Some kj ->
    (uint.Z ki <= uint.Z kj)%Z;
}.

Lemma reader_image_has_sentinel state image : (* {a reader image represents an abstract state} sentinel lookup {some nil right pointer has only occupied slots before it} *)
  reader_image_represents state image ->
  exists sentinel, read_right_ptr image sentinel = Some null /\
    forall index, (index < sentinel)%nat -> occupied_slot image index.
Proof.
  intros (_ & _ & _ & _ & _ & entries & sentinel & unused & Hrecords &
    Hnil & Hoccupied & _).
  exists (length entries).
  unfold occupied_slot, read_right_ptr.
  assert (Hlookup : forall index,
    option_map DurabilityFast.Record.Ptr'
      (nth_error (map durability_record image.(reader_records)) index) =
    option_map ConcurrentFast.Record.Ptr' (nth_error image.(reader_records) index)).
  { intros index. rewrite nth_error_map. destruct (nth_error image.(reader_records) index); reflexivity. } (* destruct separates the record returned by lookup from the missing-index case *)
  split.
  - rewrite <- Hlookup, Hrecords, nth_error_app2 by lia.
    rewrite Nat.sub_diag. exact (f_equal Some Hnil).
  - intros index Hindex.
    rewrite <- Hlookup, Hrecords, nth_error_app1 by lia.
    destruct (nth_error entries index) as [record|] eqn:Hrecord.
    + exists record.(DurabilityFast.Record.Ptr'). split; first reflexivity.
      intros Hnull. apply Hoccupied.
      apply in_map_iff. exists record. split; first exact Hnull.
      eapply nth_error_In. exact Hrecord.
    + apply nth_error_None in Hrecord. lia. (* apply uses nth_error_None for the equivalence between a missing list lookup and an out-of-bounds index *)
Qed.

Lemma reader_view_occupied_prefix state image : (* {a well-formed reader image} occupied-prefix characterization {the occupied slots are exactly those before a nil sentinel} *)
  reader_view_wf state image ->
  exists sentinel, read_right_ptr image sentinel = Some null /\
    forall index, occupied_slot image index <-> (index < sentinel)%nat.
Proof.
  intros [Hrepresents _ Hsuffix _].
  destruct (reader_image_has_sentinel _ _ Hrepresents) as (sentinel & Hnil & Hprefix). (* destruct uses reader_image_has_sentinel, which shows that a represented image has a nil sentinel preceded only by occupied slots *)
  exists sentinel. split; first exact Hnil.
  intros index. split; last apply Hprefix.
  intros (ptr & Hptr & Hnonnull).
  destruct (decide (index < sentinel)%nat) as [Hlt | Hge]; first exact Hlt. (* destruct takes the two cases of the tested proposition and records their hypotheses *)
  exfalso. apply Hnonnull. eapply (Hsuffix sentinel index ptr); [lia | exact Hnil | exact Hptr].
Qed.

Lemma occupied_slot_cases state image index : (* {a well-formed reader image and an occupied slot} slot classification {the slot contains a visible binding or is masked} *)
  reader_view_wf state image -> occupied_slot image index ->
  (exists key ptr, visible_binding image index key ptr) \/ masked_slot image index.
Proof.
  intros Hview (ptr & Hright & Hnonnull).
  assert (Hleft : exists left, read_left_ptr image index = Some left).
  { destruct index as [|previous].
    - eexists. reflexivity.
    - destruct (reader_view_occupied_prefix _ _ Hview) as (sentinel & _ & Hprefix). (* destruct uses reader_view_occupied_prefix for the characterization of occupied slots as those before the sentinel *)
      assert (Hindex : (S previous < sentinel)%nat).
      { apply Hprefix. exists ptr. auto. }
      destruct (proj2 (Hprefix previous) ltac:(lia)) as (left & Hleft & _).
      exists left. exact Hleft. }
  destruct Hleft as (left & Hleft).
  destruct (decide (left = ptr)) as [-> | Hdifferent]. (* destruct takes the two cases of the tested proposition and records their hypotheses *)
  - right. exists ptr. auto.
  - left.
    unfold read_right_ptr in Hright.
    destruct (nth_error image.(reader_records) index) as [record|] eqn:Hrecord; last discriminate. (* destruct separates the record returned by lookup from the missing-index case *)
    exists record.(ConcurrentFast.Record.Key'), ptr, left.
    unfold read_key, read_right_ptr. rewrite Hrecord. auto.
Qed.

Definition empty_reader_state (addr : loc) (capacity : w64) : WDFastSpec.State := (* build an empty abstract state for the node address and requested capacity *)
  {| WDFastSpec.node_addr := addr;
     WDFastSpec.node_capacity := sint.nat capacity;
     WDFastSpec.node_valid_pairs := [] |}.

Definition new_node_image (marker : loc) (records : slice.t) (capacity : w64) : reader_image := (* build the initial image with a zero count, forward direction, and zero-valued records *)
  {| reader_header := ConcurrentFast.Node.mk marker (zero_val _) null records
       (W64 0) capacity (W64 0);
     reader_records := replicate (S (sint.nat capacity)) (zero_val ConcurrentFast.Record.t) |}.

Local Lemma new_node_right_ptr_nil marker records capacity index ptr : (* {a right-pointer lookup succeeds in the constructor's initial image} read_right_ptr {the pointer is nil} *)
  read_right_ptr (new_node_image marker records capacity) index = Some ptr -> ptr = null.
Proof.
  change (option_map ConcurrentFast.Record.Ptr'
    (nth_error (replicate (S (sint.nat capacity)) (zero_val ConcurrentFast.Record.t)) index) =
    Some ptr -> ptr = null).
  generalize (S (sint.nat capacity)) as len.
  intros len. revert index.
  induction len as [|len IH]; intros index. (* induction follows the length of the zero-filled record list so each successful lookup has a nil pointer *)
  - intros Hptr. destruct index; discriminate.
  - intros Hptr. rewrite replicate_S in Hptr.
    destruct index as [|index]; simpl in Hptr. (* destruct splits index into its possible constructors *)
    + by inversion Hptr.
    + exact (IH index Hptr).
Qed.

Lemma new_node_reader_view addr marker records capacity : (* {a non-nil node address and marker and an admissible capacity} new_node_image {the reader image is well-formed for the empty abstract state} *)
  addr ≠ null -> marker ≠ null -> (0 < sint.Z capacity < 2^63 - 1)%Z ->
  reader_view_wf (empty_reader_state addr capacity) (new_node_image marker records capacity).
Proof.
  intros Haddr Hmarker Hcapacity.
  assert (Hcap_nat : Z.of_nat (sint.nat capacity) = sint.Z capacity).
  { unfold sint.nat. apply Z2Nat.id. lia. }
  constructor. (* constructor reduces the goal to the fields or premises of the required property *)
  - unfold reader_image_represents, WDFastSpec.recoverable_node_image.
    cbn [empty_reader_state new_node_image reader_header reader_records durability_header].
    split.
    { unfold WDFastSpec.state_wf.
      cbn [empty_reader_state WDFastSpec.node_addr WDFastSpec.node_capacity WDFastSpec.node_valid_pairs].
      rewrite Hcap_nat.
      repeat split; try assumption; try lia.
      - simpl. lia.
      - constructor.
      - simpl. tauto.
      - constructor. }
    split; first reflexivity.
    split; first by rewrite Hcap_nat.
    split; first by rewrite length_map length_replicate.
    split.
    { change (WDFastSpec.valid_pairs marker
        (durability_record (zero_val ConcurrentFast.Record.t) ::
          map durability_record (replicate (sint.nat capacity) (zero_val ConcurrentFast.Record.t))) = []).
      reflexivity. }
    exists [], (durability_record (zero_val ConcurrentFast.Record.t)),
      (map durability_record (replicate (sint.nat capacity) (zero_val ConcurrentFast.Record.t))).
    simpl. split; first reflexivity. split; first reflexivity.
    split; first tauto.
    left. constructor; [set_solver | constructor].
  - exact Hmarker.
  - intros i j ptr _ _ Hptr. eapply new_node_right_ptr_nil. exact Hptr. (* eapply uses new_node_right_ptr_nil, which shows that every right pointer in the initial image is nil *)
  - intros i j ki kj _ (ptr & Hptr & Hnonnull) _ _ _.
    exfalso. apply Hnonnull. eapply new_node_right_ptr_nil. exact Hptr.
Qed.

Section NewNode. (* prove that the generated constructor creates an empty node that readers can use *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions}. (* assume the Go and generated FAST semantics used by this section *)
Collection ConstructorSemantics := sem + fast_sem. (* group the Go and FAST assumptions for this section *)
Local Set Default Proof Using "ConstructorSemantics". (* use the named assumptions as the default for proofs in this section *)

(** whole-struct ownership for the generated constructor's allocations *)
#[global] Program Instance concurrent_record_pointsto : TypedPointsto (Σ:=Σ) ConcurrentFast.Record.t := (* represent ownership of a concurrent record as ownership of its key and pointer fields *)
  {| typed_pointsto_def l v dq :=
    ("Key" ∷ l.[ConcurrentFast.Record.t, "Key"] ↦{dq} v.(ConcurrentFast.Record.Key') ∗
     "Ptr" ∷ l.[ConcurrentFast.Record.t, "Ptr"] ↦{dq} v.(ConcurrentFast.Record.Ptr') ∗
     True)%I |}.
Final Obligation. solve_typed_pointsto_agree. Qed. (* prove that two shares of the same record agree on its value *) (* solve_typed_pointsto_agree derives record or node equality from agreement of the underlying fields *)

#[global] Instance concurrent_record_into_val : (* register how the generated record value is represented in Goose *)
  IntoValTypedUnderlying ConcurrentFast.Record.t ConcurrentFast.Recordⁱᵐᵖˡ.
Proof. solve_into_val_typed_struct. Qed. (* solve_into_val_typed_struct builds the typed Goose value representation from the struct fields *)

#[global] Program Instance concurrent_node_pointsto : TypedPointsto (Σ:=Σ) ConcurrentFast.Node.t := (* represent ownership of a concurrent node as ownership of its individual fields *)
  {| typed_pointsto_def l v dq :=
    ("LeftmostPtr" ∷ l.[ConcurrentFast.Node.t, "LeftmostPtr"] ↦{dq} v.(ConcurrentFast.Node.LeftmostPtr') ∗
     "Lock" ∷ l.[ConcurrentFast.Node.t, "Lock"] ↦{dq} v.(ConcurrentFast.Node.Lock') ∗
     "SiblingPtr" ∷ l.[ConcurrentFast.Node.t, "SiblingPtr"] ↦{dq} v.(ConcurrentFast.Node.SiblingPtr') ∗
     "Records" ∷ l.[ConcurrentFast.Node.t, "Records"] ↦{dq} v.(ConcurrentFast.Node.Records') ∗
     "Cnt" ∷ l.[ConcurrentFast.Node.t, "Cnt"] ↦{dq} v.(ConcurrentFast.Node.Cnt') ∗
     "NodeCapacity" ∷ l.[ConcurrentFast.Node.t, "NodeCapacity"] ↦{dq} v.(ConcurrentFast.Node.NodeCapacity') ∗
     "SearchDirFlag" ∷ l.[ConcurrentFast.Node.t, "SearchDirFlag"] ↦{dq} v.(ConcurrentFast.Node.SearchDirFlag') ∗
     True)%I |}.
Final Obligation. solve_typed_pointsto_agree. Qed. (* prove that two shares of the same node agree on its value *) (* solve_typed_pointsto_agree derives record or node equality from agreement of the underlying fields *)

#[global] Instance concurrent_node_into_val : (* register how the generated node value is represented in Goose *)
  IntoValTypedUnderlying ConcurrentFast.Node.t ConcurrentFast.Nodeⁱᵐᵖˡ.
Proof. solve_into_val_typed_struct. Qed. (* solve_into_val_typed_struct builds the typed Goose value representation from the struct fields *)

Local Lemma wp_newLeftmostMarker : (* {no additional heap resources} newLeftmostMarker {returns a non-nil address} *)
  {{{ True }}}
    @! ConcurrentFast.newLeftmostMarker #()
  {{{ marker, RET #marker; ⌜marker ≠ null⌝ }}}.
Proof.
  wp_start. (* wp_start enters the generated Go body and exposes its initial proof state *)
  unfold New.code.math.math.MaxInt.
  wp_auto.
  wp_alloc marker as "Hmarker".
  iDestruct (typed_pointsto_not_null with "Hmarker") as %Hmarker. (* iDestruct uses typed_pointsto_not_null for the fact that an owned heap object has a non-nil address *)
  wp_auto.
  wp_end.
Qed.

Lemma wp_NewNode_reader_view (capacity : w64) : (* {a positive signed capacity below the constructor's upper bound} NewNode {returns an allocated node whose initial reader image represents the empty state} *)
  {{{ ⌜(0 < sint.Z capacity < 2^63 - 1)%Z⌝ }}}
    @! ConcurrentFast.NewNode #capacity
  {{{ (addr marker : loc) (records : slice.t), RET #addr;
      ⌜reader_view_wf (empty_reader_state addr capacity) (new_node_image marker records capacity)⌝ ∗
      addr ↦ (new_node_image marker records capacity).(reader_header) ∗
      records ↦* (new_node_image marker records capacity).(reader_records) }}}.
Proof.
  wp_start as "%Hcapacity".
  unfold New.code.math.math.MaxInt64.
  wp_auto.
  assert (Hpositive : bool_decide (sint.Z capacity <= sint.Z (W64 0))%Z = false).
  { apply bool_decide_false. word. }
  rewrite Hpositive. wp_auto.
  assert (Hbelow_max :
    bool_decide (sint.Z (W64 9223372036854775807) <= sint.Z capacity)%Z = false).
  { apply bool_decide_false. word. }
  rewrite Hbelow_max. wp_auto.
  wp_apply wp_newLeftmostMarker as (marker) "%Hmarker". (* wp_apply uses wp_newLeftmostMarker, which shows that the generated marker constructor returns a non-nil address *)
  wp_apply (wp_slice_make2 (V := ConcurrentFast.Record.t)) as (records) "[Hrecords _]"; first word. (* wp_apply uses wp_slice_make2 for slice allocation, giving ownership of the zero-initialized records *)
  wp_alloc addr as "Hnode".
  iDestruct (typed_pointsto_not_null with "Hnode") as %Haddr. (* iDestruct uses typed_pointsto_not_null for the fact that an owned heap object has a non-nil address *)
  wp_auto.
  iApply ("HΦ" $! addr marker records).
  iSplit; first by iPureIntro; apply new_node_reader_view. (* apply uses new_node_reader_view, which shows that a fresh image meets the reader conditions and represents the empty state *)
  replace (sint.nat (word.add capacity (W64 1))) with (S (sint.nat capacity)) in * by word.
  iFrame.
Qed.
End NewNode.

From New.proof.sync Require Import atomic. (* use the proof rules for atomic loads, stores, and arithmetic *)
Require WriteDurability. (* reuse the insert layout definitions and image lemmas from the durability proof *)

Record forward_insert_progress (before after : reader_image) : Prop := { (* keep the direction and marker fixed, preserve occupied slots, and let visible bindings move only right and keys in occupied slots only decrease or stay equal *)
  forward_direction_fixed : (* the direction flag is the same in both samples *)
    before.(reader_header).(ConcurrentFast.Node.SearchDirFlag') =
    after.(reader_header).(ConcurrentFast.Node.SearchDirFlag');
  forward_leftmost_fixed : read_left_ptr before O = read_left_ptr after O; (* the leftmost pointer is the same in both samples *)
  forward_occupied_persists : forall index, occupied_slot before index -> occupied_slot after index; (* an occupied slot in the earlier image stays occupied in the later image *)
  forward_binding_moves_right : forall index key ptr, visible_binding before index key ptr -> (* a visible binding stays at its index or moves to a later index *)
    exists next, (index <= next)%nat /\ visible_binding after next key ptr;
  forward_key_decreases : forall index old_key new_key, (* the key in a slot that was already occupied can only stay the same or decrease *)
    occupied_slot before index ->
    read_key before index = Some old_key -> read_key after index = Some new_key ->
    (uint.Z new_key <= uint.Z old_key)%Z;
}.

Local Lemma occupied_slot_key image index : (* {the slot is occupied} read_key {there is a key at that slot} *)
  occupied_slot image index -> exists key, read_key image index = Some key.
Proof.
  intros (ptr & Hptr & _).
  unfold read_right_ptr in Hptr. unfold read_key.
  destruct (nth_error image.(reader_records) index) as [record|]; last discriminate. (* destruct uses the successful pointer lookup to recover the record that also contains the key *)
  eauto.
Qed.

Lemma forward_insert_progress_refl image : forward_insert_progress image image. (* {any reader image} forward_insert_progress {the image is related to itself} *)
Proof.
  constructor; try reflexivity. (* constructor reduces the goal to the fields or premises of the required property *)
  - auto.
  - intros index key ptr Hbinding. exists index. auto.
  - intros index old_key new_key _ Hold Hnew. rewrite Hold in Hnew.
    injection Hnew as ->. lia. (* injection derives equality of the arguments to the matching constructors *)
Qed.

Lemma forward_insert_progress_trans a b c : (* {forward progress from the first image to the second and from the second to the third} forward_insert_progress {the first image is related to the third} *)
  forward_insert_progress a b -> forward_insert_progress b c -> forward_insert_progress a c.
Proof.
  intros [Habdir Habmarker Haboccupied Habbinding Habkey]
    [Hbcdir Hbcmarker Hbcoccupied Hbcbinding Hbckey].
  constructor. (* constructor reduces the goal to the fields or premises of the required property *)
  - congruence.
  - congruence.
  - auto.
  - intros index key ptr Hbinding.
    destruct (Habbinding _ _ _ Hbinding) as (middle & Hfirst & Hbinding').
    destruct (Hbcbinding _ _ _ Hbinding') as (next & Hsecond & Hbinding'').
    exists next. split; [lia | exact Hbinding''].
  - intros index old_key new_key Hoccupied Hold Hnew.
    pose proof (Haboccupied _ Hoccupied) as Hmiddle_occupied.
    destruct (occupied_slot_key _ _ Hmiddle_occupied) as (middle & Hmiddle). (* destruct uses occupied_slot_key, which shows that a slot with a non-nil pointer also has a readable key *)
    pose proof (Habkey _ _ _ Hoccupied Hold Hmiddle).
    pose proof (Hbckey _ _ _ Hmiddle_occupied Hmiddle Hnew). lia.
Qed.

(** a changed counter marks the end of a forward scan interval. The other
    case records progress inside a single interval *)
Definition insert_observation_step (before after : reader_image) : Prop := (* allow forward progress within a direction interval or a strict increase in the direction counter *)
  forward_insert_progress before after \/
  (uint.Z before.(reader_header).(ConcurrentFast.Node.SearchDirFlag') <
   uint.Z after.(reader_header).(ConcurrentFast.Node.SearchDirFlag'))%Z.

Lemma insert_observation_step_refl image : insert_observation_step image image. (* {any reader image} insert_observation_step {an observation may start and end at that image} *)
Proof. left. apply forward_insert_progress_refl. Qed. (* left selects unchanged-direction progress, and apply uses reflexivity of that relation *)

Lemma insert_observation_step_trans a b c : (* {two consecutive observation steps} insert_observation_step {the first and last images are related} *)
  insert_observation_step a b -> insert_observation_step b c -> insert_observation_step a c.
Proof.
  intros [Hab|Hab] [Hbc|Hbc].
  - left. eapply forward_insert_progress_trans; eauto. (* eapply uses forward_insert_progress_trans for transitivity of forward progress across successive images *)
  - right. by rewrite (forward_direction_fixed _ _ Hab).
  - right. by rewrite -(forward_direction_fixed _ _ Hbc).
  - right. lia.
Qed.

Lemma insert_observation_same_direction before after : (* {an observation step with equal direction counters} forward_insert_progress {the two images satisfy the forward progress relation} *)
  insert_observation_step before after ->
  before.(reader_header).(ConcurrentFast.Node.SearchDirFlag') =
    after.(reader_header).(ConcurrentFast.Node.SearchDirFlag') ->
  forward_insert_progress before after.
Proof. intros [Hprogress|Hcounter] Hsame; [exact Hprogress | rewrite Hsame in Hcounter; lia]. Qed. (* intros splits the observation cases and lia rules out a strict counter increase at an unchanged direction *)

Local Definition image_with_records header records : reader_image := (* build a reader image from a header and a record list *)
  {| reader_header := header; reader_records := records |}.

Local Definition image_at_slot header prefix key ptr suffix : reader_image := (* build an image with the given key and pointer at the end of the prefix *)
  image_with_records header (prefix ++ ConcurrentFast.Record.mk key ptr :: suffix).

Local Lemma read_at_slot header prefix key ptr suffix : (* {an image built from a prefix, target pair, and suffix} read_key and read_right_ptr at the prefix length {the reads return the supplied key and right pointer} *)
  let image := image_at_slot header prefix key ptr suffix in
  read_key image (length prefix) = Some key /\ read_right_ptr image (length prefix) = Some ptr.
Proof.
  intros image. unfold read_key, read_right_ptr, image, image_at_slot, image_with_records.
  cbn [reader_records].
  rewrite nth_error_app2; last lia. by rewrite Nat.sub_diag. (* rewrite uses nth_error_app2 for the lookup rule for the suffix, subtracting the prefix length from the index *)
Qed.

Local Lemma read_outside_slot header prefix k1 k2 p1 p2 suffix index : (* {two images differ only in the target record} read_key and read_right_ptr outside the target {the reads agree between the two images} *)
  index ≠ length prefix ->
  read_key (image_at_slot header prefix k1 p1 suffix) index =
    read_key (image_at_slot header prefix k2 p2 suffix) index /\
  read_right_ptr (image_at_slot header prefix k1 p1 suffix) index =
    read_right_ptr (image_at_slot header prefix k2 p2 suffix) index.
Proof.
  intros Hne. unfold read_key, read_right_ptr, image_at_slot, image_with_records.
  cbn [reader_records].
  destruct (decide (index < length prefix)%nat) as [Hlt|Hge]. (* destruct distinguishes indices before the slot from indices in the remainder of the list *)
  - by rewrite !nth_error_app1 //. (* rewrite uses nth_error_app1 for the lookup rule for an index in the first part of a concatenation *)
  - rewrite !nth_error_app2; try lia. (* rewrite uses nth_error_app2 for the lookup rule for the suffix, subtracting the prefix length from the index *)
    destruct (index - length prefix)%nat eqn:Hoffset; first lia. done.
Qed.

Local Lemma read_left_outside_slot header prefix k1 k2 p1 p2 suffix index : (* {two images differ only in the target record} read_left_ptr away from the following slot {the reads agree between the two images} *)
  index ≠ S (length prefix) ->
  read_left_ptr (image_at_slot header prefix k1 p1 suffix) index =
    read_left_ptr (image_at_slot header prefix k2 p2 suffix) index.
Proof.
  intros Hne. destruct index as [|index]; first reflexivity. (* destruct splits index into its possible constructors *)
  apply read_outside_slot. congruence. (* apply uses read_outside_slot for unchanged reads at every other slot *)
Qed.

Local Lemma read_next_slot header prefix key ptr next suffix : (* {an image with a next record after the target} read the following slot {its key and right pointer come from that record and its left pointer comes from the target} *)
  let image := image_at_slot header prefix key ptr (next :: suffix) in
  read_key image (S (length prefix)) = Some next.(ConcurrentFast.Record.Key') /\
  read_right_ptr image (S (length prefix)) = Some next.(ConcurrentFast.Record.Ptr').
Proof.
  intros image. unfold read_key, read_right_ptr, image, image_at_slot, image_with_records.
  cbn [reader_records]. rewrite nth_error_app2; last lia. (* rewrite uses nth_error_app2 for the lookup rule for the suffix, subtracting the prefix length from the index *)
  replace (S (length prefix) - length prefix)%nat with 1%nat by lia. done. (* replace puts the expression in the form expected by the next lemma, with a separate equality goal *)
Qed.

Local Lemma binding_transfer before after index key ptr : (* {a visible binding and matching key and neighbor reads at its slot in two images} binding visibility {the binding remains visible at that slot in the second image} *)
  read_key before index = read_key after index ->
  read_right_ptr before index = read_right_ptr after index ->
  read_left_ptr before index = read_left_ptr after index ->
  visible_binding before index key ptr -> visible_binding after index key ptr.
Proof. unfold visible_binding. intros <- <- <-. auto. Qed. (* unfold and intros transport binding visibility through equality of the key and both pointers *)

(** changing a nil slot's key has no visible effect. For an occupied
    masked slot the same rule requires the replacement key to decrease *)
Lemma forward_insert_key_store header prefix old_key new_key ptr suffix : (* {the destination is nil, or is masked and the new key is at most the old key} key store {the updated image advances the old image under forward progress} *)
  let before := image_at_slot header prefix old_key ptr suffix in
  let after := image_at_slot header prefix new_key ptr suffix in
  (ptr = null \/
    (read_left_ptr before (length prefix) = Some ptr /\ (uint.Z new_key <= uint.Z old_key)%Z)) ->
  forward_insert_progress before after.
Proof.
  intros before after Hslot.
  destruct (read_at_slot header prefix old_key ptr suffix) as (Hkey & Hptr). (* destruct uses read_at_slot for the key and pointer stored at the updated slot *)
  destruct (read_at_slot header prefix new_key ptr suffix) as (Hkey' & Hptr').
  change (read_key before (length prefix) = Some old_key) in Hkey.
  change (read_key after (length prefix) = Some new_key) in Hkey'.
  change (read_right_ptr before (length prefix) = Some ptr) in Hptr.
  change (read_right_ptr after (length prefix) = Some ptr) in Hptr'.
  assert (Hright : forall index, read_right_ptr before index = read_right_ptr after index).
  { intros index. destruct (decide (index = length prefix)) as [->|Hne]. (* destruct separates the updated slot from every unchanged slot *)
    - congruence.
    - apply read_outside_slot. exact Hne. } (* apply uses read_outside_slot for unchanged reads at every other slot *)
  assert (Hleft : forall index, read_left_ptr before index = read_left_ptr after index).
  { intros index. destruct index; [reflexivity | apply Hright]. }
  constructor; try reflexivity.
  - intros index. unfold occupied_slot. by rewrite Hright.
  - intros index key value Hbinding. exists index. split; first lia.
    destruct (decide (index = length prefix)) as [->|Hne].
    + destruct Hbinding as (left & _ & Hvalue & Hnonnull & Hleft' & Hneq).
      rewrite Hptr in Hvalue. injection Hvalue as <-. (* injection derives equality of the arguments to the matching constructors *)
      destruct Hslot as [Hnull | [Heq _]]; [contradiction | congruence].
    + eapply binding_transfer; [apply read_outside_slot; exact Hne | apply Hright | apply Hleft | done]. (* eapply uses binding_transfer for preservation of visibility when all three fields read at the slot agree *)
  - intros index k1 k2 Hoccupied Hread Hread'.
    destruct (decide (index = length prefix)) as [->|Hne].
    + rewrite Hkey in Hread. rewrite Hkey' in Hread'.
      injection Hread as <-. injection Hread' as <-.
      destruct Hslot as [Hnull | [_ Hdecrease]]; last exact Hdecrease.
      destruct Hoccupied as (value & Hvalue & Hnonnull). congruence.
    + assert (Hsame : read_key before index = read_key after index) by
        (apply read_outside_slot; exact Hne).
      rewrite Hsame Hread' in Hread. injection Hread as ->. lia.
Qed.

(** a pointer update can hide its destination's old binding only if that
    binding is masked already or becomes visible in the next slot *)
Lemma forward_insert_pointer_store header prefix key old_ptr new_ptr suffix : (* {a non-nil replacement pointer distinct from the next pointer and a destination whose old binding stays accounted for} pointer store {the updated image advances the old image and visible bindings stay in place or move right} *)
  let before := image_at_slot header prefix key old_ptr suffix in
  let after := image_at_slot header prefix key new_ptr suffix in
  new_ptr ≠ null ->
  read_right_ptr before (S (length prefix)) ≠ Some new_ptr ->
  (old_ptr = null \/ read_left_ptr before (length prefix) = Some old_ptr \/
    (read_key before (S (length prefix)) = Some key /\
     read_right_ptr before (S (length prefix)) = Some old_ptr /\ old_ptr ≠ new_ptr)) ->
  forward_insert_progress before after.
Proof.
  intros before after Hnew_nonnull Hnext_distinct Hdestination.
  destruct (read_at_slot header prefix key old_ptr suffix) as (Hkey & Hptr). (* destruct uses read_at_slot for the key and pointer stored at the updated slot *)
  destruct (read_at_slot header prefix key new_ptr suffix) as (Hkey' & Hptr').
  assert (Hkeys : forall index, read_key before index = read_key after index).
  { intros index. destruct (decide (index = length prefix)) as [->|Hne]. (* destruct separates the updated slot from every unchanged slot *)
    - transitivity (Some key); [exact Hkey | symmetry; exact Hkey'].
    - apply read_outside_slot. exact Hne. } (* apply uses read_outside_slot for unchanged reads at every other slot *)
  assert (Hright : forall index, index ≠ length prefix ->
      read_right_ptr before index = read_right_ptr after index).
  { intros index Hne. apply read_outside_slot. exact Hne. }
  assert (Hleft : forall index, index ≠ S (length prefix) ->
      read_left_ptr before index = read_left_ptr after index).
  { intros index Hne. apply read_left_outside_slot. exact Hne. } (* apply uses read_left_outside_slot for unchanged left pointers except at the successor of the updated slot *)
  constructor; try reflexivity.
  - intros index Hoccupied.
    destruct (decide (index = length prefix)) as [->|Hne].
    + exists new_ptr. auto.
    + unfold occupied_slot in *. by rewrite <- Hright.
  - intros index k ptr Hbinding.
    destruct (decide (index = length prefix)) as [->|Hne].
    + destruct Hbinding as (left & Hread & Hreadptr & Hnonnull & Hreadleft & Hdistinct).
      change (read_key before (length prefix) = Some key) in Hkey.
      change (read_right_ptr before (length prefix) = Some old_ptr) in Hptr.
      rewrite Hkey in Hread. rewrite Hptr in Hreadptr.
      injection Hread as ->. injection Hreadptr as ->. (* injection derives equality of the arguments to the matching constructors *)
      destruct Hdestination as [Hnull|[Hmasked|(Hnext_key & Hnext_ptr & Hnext_diff)]].
      * contradiction.
      * congruence.
      * exists (S (length prefix)). split; first lia.
        exists new_ptr. rewrite <- Hkeys, <- Hright; last lia.
        split; first exact Hnext_key.
        split; first exact Hnext_ptr. split; first exact Hnonnull.
        split; [exact Hptr' | congruence].
    + exists index. split; first lia.
      destruct (decide (index = S (length prefix))) as [->|Hother]. (* destruct takes the two cases of the tested proposition and records their hypotheses *)
      * destruct Hbinding as (left & Hread & Hreadptr & Hnonnull & _ & _).
        exists new_ptr. rewrite <- Hkeys, <- Hright; last lia.
        split; first exact Hread.
        split; first exact Hreadptr. split; first exact Hnonnull.
        split; first exact Hptr'. congruence.
      * eapply binding_transfer; [apply Hkeys | apply Hright; done | apply Hleft; done | done]. (* eapply uses binding_transfer for preservation of visibility when all three fields read at the slot agree *)
  - intros index k1 k2 _ Hread Hread'.
    rewrite Hkeys Hread' in Hread. injection Hread as ->. lia.
Qed.

(** these local ordering conditions express what the insert loop must
    supply at a changed slot. The neighboring keys can be equal, as in
    the duplicate pair made during a shift *)
Local Lemma reader_view_store_at_slot state state' header prefix k1 k2 p1 p2 suffix : (* {a well-formed original image and a one-slot update satisfying the local layout and order conditions} record update {the resulting reader view is well-formed for the state it represents} *)
  let before := image_at_slot header prefix k1 p1 suffix in
  let after := image_at_slot header prefix k2 p2 suffix in
  reader_view_wf state before ->
  reader_image_represents state' after ->
  (p2 ≠ null -> forall index, (index < length prefix)%nat -> occupied_slot before index) ->
  (p2 = null -> forall index, (length prefix < index)%nat -> ~ occupied_slot before index) ->
  (p2 ≠ null -> forall index key, occupied_slot before index -> read_key before index = Some key ->
    ((index < length prefix)%nat -> (uint.Z key <= uint.Z k2)%Z) /\
    ((length prefix < index)%nat -> (uint.Z k2 <= uint.Z key)%Z)) ->
  reader_view_wf state' after.
Proof.
  intros before after Hbefore Hrep Hprefix Hsuffix Horder.
  destruct (read_at_slot header prefix k2 p2 suffix) as (Hkey & Hptr). (* destruct uses read_at_slot for the key and pointer stored at the updated slot *)
  assert (Houtside : forall index, index ≠ length prefix -> (* assert records that reads outside the changed slot keep their values *)
    read_key before index = read_key after index /\
    read_right_ptr before index = read_right_ptr after index).
  { intros index Hne. apply read_outside_slot. exact Hne. } (* apply uses read_outside_slot for unchanged reads at every other slot *)
  assert (Hoccupied : forall index, index ≠ length prefix ->
    (occupied_slot before index <-> occupied_slot after index)).
  { intros index Hne. unfold occupied_slot. by rewrite (proj2 (Houtside index Hne)). }
  assert (Hset_ptr : forall ptr,
    read_right_ptr after (length prefix) = Some ptr -> ptr = p2).
  { intros ptr Hread. change (read_right_ptr after (length prefix) = Some p2) in Hptr. congruence. }
  constructor.
  - exact Hrep.
  - exact (reader_view_marker _ _ Hbefore).
  - intros i j ptr Hij Hi Hj.
    destruct (decide (i = length prefix)) as [->|Hi_ne]. (* destruct separates the updated slot from every unchanged slot *)
    + destruct (decide (j = length prefix)) as [->|Hj_ne]; first congruence.
      destruct (decide (ptr = null)) as [Heq|Hnonnull]; first exact Heq. (* destruct separates the nil and non-nil pointer cases *)
      exfalso. apply (Hsuffix (eq_sym (Hset_ptr null Hi)) j); first lia.
      apply Hoccupied; last by exists ptr. exact Hj_ne.
    + destruct (decide (j = length prefix)) as [->|Hj_ne].
      * destruct (decide (ptr = null)) as [Heq|Hnonnull]; first exact Heq.
        exfalso. assert (Hp2 : p2 ≠ null) by (rewrite <- (Hset_ptr ptr Hj); exact Hnonnull).
        destruct (Hprefix Hp2 i ltac:(lia)) as (value & Hread & Hnonzero).
        rewrite (proj2 (Houtside i Hi_ne)) Hi in Hread. congruence.
      * eapply (reader_view_nil_suffix _ _ Hbefore i j ptr Hij).
        -- by rewrite (proj2 (Houtside i Hi_ne)).
        -- by rewrite (proj2 (Houtside j Hj_ne)).
  - intros i j ki kj Hij Hi Hj Hki Hkj.
    destruct (decide (i = length prefix)) as [->|Hi_ne].
    + assert (Hj_ne : j ≠ length prefix) by lia.
      destruct Hi as (value & Hread & Hnonnull).
      assert (Hp2 : p2 ≠ null) by (rewrite <- (Hset_ptr value Hread); exact Hnonnull).
      change (read_key after (length prefix) = Some k2) in Hkey.
      rewrite Hkey in Hki. injection Hki as <-. (* injection derives equality of the arguments to the matching constructors *)
      assert (Hoccupied_before : occupied_slot before j) by (by apply Hoccupied).
      rewrite <- (proj1 (Houtside j Hj_ne)) in Hkj.
      apply (proj2 (Horder Hp2 j kj Hoccupied_before Hkj)). lia.
    + destruct (decide (j = length prefix)) as [->|Hj_ne].
      * destruct Hj as (value & Hread & Hnonnull).
        assert (Hp2 : p2 ≠ null) by (rewrite <- (Hset_ptr value Hread); exact Hnonnull).
        change (read_key after (length prefix) = Some k2) in Hkey.
        rewrite Hkey in Hkj. injection Hkj as <-.
        assert (Hoccupied_before : occupied_slot before i) by (by apply Hoccupied).
        rewrite <- (proj1 (Houtside i Hi_ne)) in Hki.
        apply (proj1 (Horder Hp2 i ki Hoccupied_before Hki)). lia.
      * eapply (reader_view_keys_ordered _ _ Hbefore i j ki kj Hij).
        -- by apply Hoccupied.
        -- by apply Hoccupied.
        -- by rewrite (proj1 (Houtside i Hi_ne)).
        -- by rewrite (proj1 (Houtside j Hj_ne)).
Qed.

Local Lemma recoverable_same_pointers state header before after : (* {recoverable records and replacements with the same pointer list and decoded pairs} replace the records {the image remains recoverable for the same state} *)
  WDFastSpec.recoverable_node_image state header before ->
  map DurabilityFast.Record.Ptr' after = map DurabilityFast.Record.Ptr' before ->
  WDFastSpec.valid_pairs header.(DurabilityFast.Node.LeftmostPtr') after =
    WDFastSpec.valid_pairs header.(DurabilityFast.Node.LeftmostPtr') before ->
  WDFastSpec.recoverable_node_image state header after.
Proof.
  intros (Hwf & Hsibling & Hcapacity & Hlength & Hdecode & entries & sentinel & unused &
    Hsplit & Hnil & Hnonnull & Hshape) Hptrs Hsame.
  assert (Hlength' : length after = length before).
  { apply (f_equal length) in Hptrs. by rewrite !length_map in Hptrs. }
  unfold WDFastSpec.recoverable_node_image. rewrite Hlength' Hsame.
  refine (conj Hwf (conj Hsibling (conj Hcapacity (conj Hlength (conj Hdecode _))))).
  rewrite Hsplit in Hptrs.
  assert (Hlayout : forall prefix tail records,
    map DurabilityFast.Record.Ptr' records =
      map DurabilityFast.Record.Ptr' (prefix ++ sentinel :: tail) ->
    exists prefix' sentinel' tail', records = prefix' ++ sentinel' :: tail' /\
      map DurabilityFast.Record.Ptr' prefix' = map DurabilityFast.Record.Ptr' prefix /\
      sentinel'.(DurabilityFast.Record.Ptr') = sentinel.(DurabilityFast.Record.Ptr')).
  {
    intros prefix. induction prefix as [|first prefix IH]; intros tail [|record records] Hptrs'; (* induction reconstructs the same sentinel split in the projected pointer list *)
      cbn [app List.map] in Hptrs'; try discriminate.
    - injection Hptrs' as Hp _. exists [], record, records. auto. (* injection derives equality of the arguments to the matching constructors *)
    - injection Hptrs' as Hp Htail.
      destruct (IH tail _ Htail) as (prefix' & sentinel' & tail' & -> & Hprefix & Hsentinel).
      exists (record :: prefix'), sentinel', tail'. cbn [List.map app].
      by rewrite Hp Hprefix.
  }
  destruct (Hlayout entries unused after Hptrs) as
    (prefix' & sentinel' & tail' & Hsplit' & Hprefix & Hsentinel).
  exists prefix', sentinel', tail'. rewrite Hprefix Hsentinel. auto.
Qed.

Local Lemma decode_key_update prefix suffix left ptr k1 k2 : (* {the target slot is nil or its key is masked by equal pointers} valid_pairs after changing the key {the decoded pairs are unchanged} *)
  (ptr = null \/
    read_left_ptr (image_at_slot
      (ConcurrentFast.Node.mk left (zero_val _) null (zero_val _) (W64 0) (W64 0) (W64 0))
      prefix k1 ptr suffix) (length prefix) = Some ptr) ->
  WDFastSpec.valid_pairs left (map durability_record (prefix ++ ConcurrentFast.Record.mk k1 ptr :: suffix)) =
  WDFastSpec.valid_pairs left (map durability_record (prefix ++ ConcurrentFast.Record.mk k2 ptr :: suffix)).
Proof.
  revert left. induction prefix as [|record prefix IH]; intros left Hslot. (* induction reaches the changed slot while preserving the decoder’s incoming pointer *)
  - cbn [app List.map durability_record read_left_ptr image_at_slot image_with_records
      reader_header ConcurrentFast.Node.LeftmostPtr' length] in *.
    destruct Hslot as [->|Heq].
    + by rewrite !WDFastSpec.valid_pairs_nil_right_pointer. (* rewrite uses WDFastSpec.valid_pairs_nil_right_pointer for the decoder stopping rule at a nil right pointer *)
    + injection Heq as ->.
      destruct (decide (ptr = null)) as [->|Hnonnull]. (* destruct separates the nil and non-nil pointer cases *)
      * by rewrite !WDFastSpec.valid_pairs_nil_right_pointer.
      * by rewrite !WDFastSpec.valid_pairs_equal_pointers. (* rewrite uses WDFastSpec.valid_pairs_equal_pointers for the decoder rule that skips a record masked by equal pointers *)
  - assert (Hslot' : ptr = null \/
      read_left_ptr (image_at_slot
        (ConcurrentFast.Node.mk record.(ConcurrentFast.Record.Ptr') (zero_val _) null
          (zero_val _) (W64 0) (W64 0) (W64 0))
        prefix k1 ptr suffix) (length prefix) = Some ptr).
    {
      destruct Hslot as [Hnil|Hmask]; first by left. right.
      destruct prefix; exact Hmask.
    }
    cbn [app List.map WDFastSpec.valid_pairs durability_record
      DurabilityFast.Record.Ptr' DurabilityFast.Record.Key'].
    case_decide; first reflexivity. (* case_decide splits the decidable proposition into a proof or a refutation *)
    rewrite (IH _ Hslot'). reflexivity. (* rewrite uses the induction hypothesis for the remaining list *)
Qed.

Lemma reader_view_key_store state header prefix old_key new_key ptr suffix : (* {a well-formed view and a nil or masked destination satisfying the ordering bounds for the key} key store {the view remains well-formed for the old state and advances by forward progress} *)
  let before := image_at_slot header prefix old_key ptr suffix in
  let after := image_at_slot header prefix new_key ptr suffix in
  reader_view_wf state before ->
  (ptr = null \/
    (read_left_ptr before (length prefix) = Some ptr /\ (uint.Z new_key <= uint.Z old_key)%Z)) ->
  (ptr ≠ null -> forall index key, (index < length prefix)%nat ->
    read_key before index = Some key -> (uint.Z key <= uint.Z new_key)%Z) ->
  reader_view_wf state after /\ forward_insert_progress before after.
Proof.
  intros before after Hview Hslot Hlower.
  split; last by apply forward_insert_key_store. (* apply uses forward_insert_key_store, which shows that writing a suitable key in a nil or masked slot preserves forward progress *)
  eapply (reader_view_store_at_slot state); first exact Hview. (* eapply uses reader_view_store_at_slot for preservation of the reader view under the slot’s local ordering and layout conditions *)
  - unfold reader_image_represents in *. apply (recoverable_same_pointers _ (* apply uses recoverable_same_pointers, which shows that with the same pointer layout and decoded pairs, the updated records still represent the same recoverable state *)
      _ (map durability_record before.(reader_records))).
    + exact (reader_view_represents _ _ Hview).
    + subst before after. by rewrite /image_at_slot /image_with_records /= !map_app.
    + subst before after. symmetry. apply decode_key_update. (* apply uses decode_key_update, which shows that changing a key under a mask or at a nil sentinel leaves the decoded pairs unchanged *)
      destruct Hslot as [Hnil|[Hmask _]]; first by left.
      right. destruct prefix; exact Hmask.
  - intros Hnonnull index Hlt.
    destruct (reader_view_occupied_prefix _ _ Hview) as (sentinel & _ & Hprefix). (* destruct uses reader_view_occupied_prefix for the characterization of occupied slots as those before the sentinel *)
    assert (Hdest : occupied_slot before (length prefix)).
    { exists ptr. split; [apply read_at_slot | exact Hnonnull]. } (* apply uses read_at_slot for the key and pointer stored at the updated slot *)
    apply Hprefix. apply Hprefix in Hdest. lia.
  - intros -> index Hlt (value & Hread & Hnonnull).
    apply Hnonnull. eapply (reader_view_nil_suffix _ _ Hview (length prefix) index value).
    + lia.
    + apply read_at_slot.
    + exact Hread.
  - intros Hnonnull index key Hoccupied Hread. split.
    + intros Hlt. eauto.
    + intros Hlt. destruct Hslot as [Hnil|[_ Hdecrease]]; first contradiction.
      eapply Z.le_trans; first exact Hdecrease.
      eapply (reader_view_keys_ordered _ _ Hview (length prefix) index old_key key Hlt).
      * exists ptr. split; [apply read_at_slot | exact Hnonnull].
      * exact Hoccupied.
      * apply read_at_slot.
      * exact Hread.
Qed.

Lemma reader_view_nonnull_pointer_store state state' header prefix key old_ptr new_ptr suffix : (* {a well-formed view and a non-nil pointer update meeting the layout conditions and representing the next state} pointer store {the next reader view is well-formed and advances the old image} *)
  let before := image_at_slot header prefix key old_ptr suffix in
  let after := image_at_slot header prefix key new_ptr suffix in
  reader_view_wf state before ->
  reader_image_represents state' after ->
  new_ptr ≠ null ->
  read_right_ptr before (S (length prefix)) ≠ Some new_ptr ->
  (old_ptr = null \/ read_left_ptr before (length prefix) = Some old_ptr \/
    (read_key before (S (length prefix)) = Some key /\
     read_right_ptr before (S (length prefix)) = Some old_ptr /\ old_ptr ≠ new_ptr)) ->
  (old_ptr = null ->
    (forall index, (index < length prefix)%nat -> occupied_slot before index) /\
    (forall index other, (index < length prefix)%nat ->
      read_key before index = Some other -> (uint.Z other <= uint.Z key)%Z)) ->
  reader_view_wf state' after /\ forward_insert_progress before after.
Proof.
  intros before after Hview Hrep Hnonnull Hnext Hdest Hnil_slot.
  split; last by apply forward_insert_pointer_store. (* apply uses forward_insert_pointer_store, which shows that under the pointer layout conditions, the store preserves forward progress, so previously visible bindings stay in place or move right *)
  destruct (reader_view_occupied_prefix _ _ Hview) as (sentinel & Hsentinel & Hprefix). (* destruct uses reader_view_occupied_prefix for the characterization of occupied slots as those before the sentinel *)
  assert (Hptr : read_right_ptr before (length prefix) = Some old_ptr) by apply read_at_slot.
  assert (Hkey : read_key before (length prefix) = Some key) by apply read_at_slot.
  eapply (reader_view_store_at_slot state); [exact Hview | exact Hrep | | congruence |]. (* eapply uses reader_view_store_at_slot for preservation of the reader view under the slot’s local ordering and layout conditions *)
  - intros _ index Hlt.
    destruct (decide (old_ptr = null)) as [Hnil|Hnonzero]. (* destruct separates the nil and non-nil pointer cases *)
    + by apply (proj1 (Hnil_slot Hnil)).
    + assert (Hoccupied : occupied_slot before (length prefix)) by (exists old_ptr; auto).
      apply Hprefix in Hoccupied. apply Hprefix. lia.
  - intros _ index other Hoccupied Hread.
    destruct (decide (old_ptr = null)) as [Hnil|Hnonzero].
    + split; first (intros Hlt; exact ((proj2 (Hnil_slot Hnil)) index other Hlt Hread)).
      intros Hlt. destruct Hoccupied as (ptr & Hreadptr & Hnonnull').
      exfalso. apply Hnonnull'.
      eapply (reader_view_nil_suffix _ _ Hview (length prefix) index ptr); [lia | congruence | done].
    + assert (Hdest_occupied : occupied_slot before (length prefix)) by (exists old_ptr; auto).
      split; intro Hlt; eapply (reader_view_keys_ordered _ _ Hview); eauto.
Qed.

Local Definition reader_add_direction (image : reader_image) : reader_image := (* increment the direction flag in a reader image *)
  let header := image.(reader_header) in
  image_with_records (ConcurrentFast.Node.mk
    header.(ConcurrentFast.Node.LeftmostPtr') header.(ConcurrentFast.Node.Lock')
    header.(ConcurrentFast.Node.SiblingPtr') header.(ConcurrentFast.Node.Records')
    header.(ConcurrentFast.Node.Cnt') header.(ConcurrentFast.Node.NodeCapacity')
    (word.add header.(ConcurrentFast.Node.SearchDirFlag') (W64 1))) image.(reader_records).

Local Definition reader_add_count (image : reader_image) : reader_image := (* increment the record count in a reader image *)
  let header := image.(reader_header) in
  image_with_records (ConcurrentFast.Node.mk
    header.(ConcurrentFast.Node.LeftmostPtr') header.(ConcurrentFast.Node.Lock')
    header.(ConcurrentFast.Node.SiblingPtr') header.(ConcurrentFast.Node.Records')
    (word.add header.(ConcurrentFast.Node.Cnt') (W64 1)) header.(ConcurrentFast.Node.NodeCapacity')
    header.(ConcurrentFast.Node.SearchDirFlag')) image.(reader_records).

Lemma reader_view_count_store state image : (* {a well-formed reader image} count increment {the same state is represented and the updated image satisfies forward progress} *)
  reader_view_wf state image ->
  reader_view_wf state (reader_add_count image) /\ forward_insert_progress image (reader_add_count image).
Proof.
  intros Hview. split.
  - destruct Hview. constructor; assumption. (* constructor reduces the goal to the fields or premises of the required property *)
  - constructor; try reflexivity.
    + auto.
    + intros index key ptr Hbinding. exists index. split; first lia.
      unfold visible_binding in *. destruct index; exact Hbinding.
    + intros index k1 k2 _ Hread Hread'. change (read_key image index = Some k2) in Hread'.
      rewrite Hread in Hread'. injection Hread' as ->. lia. (* injection derives equality of the arguments to the matching constructors *)
Qed.

Lemma reader_view_direction_store state image : (* {a well-formed reader image and a direction counter that can increase without wrapping} direction increment {the same state is represented and the images are related by an observation step} *)
  reader_view_wf state image ->
  image.(reader_header).(ConcurrentFast.Node.SearchDirFlag') ≠ W64 (2^64 - 1) ->
  reader_view_wf state (reader_add_direction image) /\
  insert_observation_step image (reader_add_direction image).
Proof.
  intros Hview Hcounter. split.
  - destruct Hview. constructor; assumption. (* constructor reuses the original image conditions after the direction-only update *)
  - right. cbn [reader_add_direction image_with_records reader_header ConcurrentFast.Node.SearchDirFlag'].
    word.
Qed.

Section ConcurrentInsertStores. (* prove the heap effects of the generated atomic record updates *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ConcurrentStoreSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ConcurrentStoreSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Lemma wp_concurrent_insert_fence : (* {no additional heap resources} mfenceIfNotTSO {returns unit} *)
  {{{ True }}} @! ConcurrentFast.mfenceIfNotTSO #() {{{ RET #(); True }}}.
Proof. wp_start. try wp_auto. by iApply "HΦ". Qed. (* wp_start and wp_auto reduce the modeled fence to its unit return *)

Local Definition owns_record_words (addr : loc) (key : w64) (ptr : loc) : iProp Σ := (* describe ownership of the key and pointer words of one concurrent record *)
  (addr.[ConcurrentFast.Record.t, "Key"] ↦ key ∗
   addr.[ConcurrentFast.Record.t, "Ptr"] ↦ ptr)%I.

Local Lemma wp_concurrent_store_key addr (old_key new_key : w64) : (* {initialized atomics and ownership of the existing key word} atomic key store {returns unit and ownership of the new key word} *)
  {{{ is_pkg_init atomic ∗ addr ↦ old_key }}}
    @! atomic.StoreUint64 #addr #new_key
  {{{ RET #(); addr ↦ new_key }}}.
Proof.
  iIntros (Φ) "(#Hatomic & Haddr) HΦ".
  wp_apply wp_StoreUint64. (* wp_apply uses wp_StoreUint64 for the atomic key store, returning ownership with the replacement value *)
  iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>". (* iApply uses fupd_mask_intro for the mask change required by the atomic rule, with a token to restore the mask *)
  iExists old_key. iFrame "Haddr". iIntros "Haddr".
  iMod "Hmask" as "_". iModIntro. iApply "HΦ". iFrame.
Qed.

Local Lemma wp_concurrent_store_ptr addr (old_ptr new_ptr : loc) : (* {initialized atomics and ownership of the existing pointer word} atomic pointer store {returns unit and ownership of the new pointer word} *)
  {{{ is_pkg_init atomic ∗ addr ↦ old_ptr }}}
    @! atomic.StorePointer #addr #new_ptr
  {{{ RET #(); addr ↦ new_ptr }}}.
Proof.
  iIntros (Φ) "(#Hatomic & Haddr) HΦ".
  wp_apply wp_StorePointer. (* wp_apply uses wp_StorePointer for the atomic pointer store, returning ownership with the replacement pointer *)
  iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>". (* iApply uses fupd_mask_intro for the mask change required by the atomic rule, with a token to restore the mask *)
  iExists old_ptr. iFrame "Haddr". iIntros "Haddr".
  iMod "Hmask" as "_". iModIntro. iApply "HΦ". iFrame.
Qed.

(** the writer's helper contract covers both generated branches *)
Lemma wp_writeInsertKeyAndMask_words addr old_key new_key old_ptr new_ptr : (* {initialized atomics and ownership of the destination key and pointer} writeInsertKeyAndMask {returns unit and ownership of the new key and mask pointer} *)
  {{{ is_pkg_init atomic ∗ owns_record_words addr old_key old_ptr }}}
    @! ConcurrentFast.writeInsertKeyAndMask #addr #new_ptr #new_key
  {{{ RET #(); owns_record_words addr new_key new_ptr }}}.
Proof.
  iIntros (Φ) "(#Hatomic & Hkey & Hptr) HΦ".
  wp_func_call. wp_call.
  wp_auto.
  case_bool_decide as Hnil. (* case_bool_decide splits the nil and non-nil pointer cases *)
  - wp_auto.
    wp_apply (wp_concurrent_store_key with "[$Hatomic $Hkey]") as "Hkey". (* wp_apply uses wp_concurrent_store_key, which shows that the atomic key store replaces the old key at the target address *)
    wp_apply (wp_concurrent_insert_fence with "[//]"). (* wp_apply uses wp_concurrent_insert_fence for the modeled fence step between atomic record accesses *)
    wp_apply (wp_concurrent_store_ptr with "[$Hatomic $Hptr]") as "Hptr". (* wp_apply uses wp_concurrent_store_ptr, which shows that the atomic pointer store replaces the old pointer at the target address *)
    wp_pures. iApply "HΦ". iFrame.
  - wp_auto.
    wp_apply (wp_concurrent_store_ptr with "[$Hatomic $Hptr]") as "Hptr".
    wp_apply (wp_concurrent_insert_fence with "[//]").
    wp_apply (wp_concurrent_store_key with "[$Hatomic $Hkey]") as "Hkey".
    wp_pures. iApply "HΦ". iFrame.
Qed.
End ConcurrentInsertStores.

Local Lemma read_predecessor header prefix key ptr suffix : (* {an image split at a chosen slot} read_left_ptr at that slot {returns the final prefix pointer or the leftmost pointer if the prefix is empty} *)
  read_left_ptr (image_at_slot header prefix key ptr suffix) (length prefix) =
  Some (fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr')).
Proof.
  induction prefix as [|record prefix IH] using rev_ind. (* reverse list induction isolates the final prefix record, whose pointer is read on the left *)
  - reflexivity.
  - rewrite length_app /= Nat.add_1_r /=.
    unfold read_right_ptr, image_at_slot, image_with_records.
    cbn [reader_records].
    rewrite <- app_assoc. rewrite nth_error_app2; last lia. rewrite Nat.sub_diag. (* rewrite uses nth_error_app2 for the lookup rule for the suffix, subtracting the prefix length from the index *)
    rewrite map_app fold_left_app. reflexivity.
Qed.

Local Lemma occupied_prefix_at_slot header prefix key ptr suffix index : (* {a prefix with no nil pointers and an index within it} occupied-slot lookup {the slot at the index is occupied} *)
  ~ In null (map DurabilityFast.Record.Ptr' (map durability_record prefix)) ->
  (index < length prefix)%nat ->
  occupied_slot (image_at_slot header prefix key ptr suffix) index.
Proof.
  intros Hnonnull Hlt.
  unfold occupied_slot, read_right_ptr, image_at_slot, image_with_records.
  cbn [reader_records]. rewrite nth_error_app1; last lia. (* rewrite uses nth_error_app1 for the lookup rule for an index in the first part of a concatenation *)
  destruct (nth_error prefix index) as [record|] eqn:Hrecord. (* destruct separates the record returned by lookup from the missing-index case *)
  - exists record.(ConcurrentFast.Record.Ptr'). split; first reflexivity.
    intros Hnil. apply Hnonnull. apply in_map_iff. exists (durability_record record).
    split; first exact Hnil. apply in_map. eapply nth_error_In. exact Hrecord.
  - apply nth_error_None in Hrecord. lia. (* apply uses nth_error_None for the equivalence between a missing list lookup and an out-of-bounds index *)
Qed.

(** at a nil destination, the key is prepared while invisible, and the
    subsequent pointer store exposes it at the end of the occupied prefix *)
Lemma reader_view_prepare_nil_slot state header prefix old_key new_key next unused : (* {a well-formed view with a nil destination and a valid non-nil predecessor and key ordering} prepare a nil slot {the key write and mask write both preserve the old reader view and forward progress} *)
  let before := image_at_slot header prefix old_key null (next :: unused) in
  let keyed := image_at_slot header prefix new_key null (next :: unused) in
  let predecessor := fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr') in
  let after := image_at_slot header prefix new_key predecessor (next :: unused) in
  reader_view_wf state before ->
  next.(ConcurrentFast.Record.Ptr') = null ->
  predecessor ≠ null ->
  ~ In null (map DurabilityFast.Record.Ptr' (map durability_record prefix)) ->
  NoDup (header.(ConcurrentFast.Node.LeftmostPtr') ::
      map DurabilityFast.Record.Ptr' (map durability_record prefix)) ->
  (forall index key, (index < length prefix)%nat -> read_key before index = Some key ->
    (uint.Z key <= uint.Z new_key)%Z) ->
  (reader_view_wf state keyed /\ forward_insert_progress before keyed) /\
  (reader_view_wf state after /\ forward_insert_progress keyed after).
Proof.
  intros before keyed predecessor after Hview Hnext Hpred Hnonnull Hunique Hlower.
  destruct (reader_view_key_store state header prefix old_key new_key null (next :: unused))
    as [Hkeyed Hkey]; [exact Hview | by left | contradiction |].
  split; first by split.
  eapply reader_view_nonnull_pointer_store; first exact Hkeyed. (* eapply uses reader_view_nonnull_pointer_store, which shows that a non-nil pointer store gives a valid next reader view and forward progress under its local conditions *)
  - unfold reader_image_represents in *. subst after keyed.
    rewrite /image_at_slot /image_with_records /= map_app /=.
    eapply (WriteDurability.recoverable_node_image_mask_old_sentinel state (durability_header header) (* eapply uses WriteDurability.recoverable_node_image_mask_old_sentinel, which shows that copying the preceding pointer into the old sentinel masks that slot and leaves the next sentinel in place *)
      (map durability_record prefix) (DurabilityFast.Record.mk new_key null) (durability_record next)
      (map durability_record unused)); try assumption; try reflexivity.
    pose proof (reader_view_represents _ _ Hkeyed) as Hrep.
    unfold reader_image_represents in Hrep.
    by rewrite /image_at_slot /image_with_records /= map_app in Hrep.
  - exact Hpred.
  - intros Hnext_ptr. destruct (read_next_slot header prefix new_key null next unused) as [_ Hread]. (* destruct uses read_next_slot, which shows that the following slot yields its own key and right pointer and uses the chosen slot's pointer as its left pointer *)
    change (read_right_ptr keyed (S (length prefix)) = Some predecessor) in Hnext_ptr.
    rewrite Hread Hnext in Hnext_ptr. injection Hnext_ptr as Heq. auto. (* injection derives equality of the arguments to the matching constructors *)
  - by left.
  - intros _. split.
    + intros index Hlt. subst keyed. by apply occupied_prefix_at_slot. (* apply uses occupied_prefix_at_slot, which shows that every slot in a prefix with non-nil pointers is occupied *)
    + intros index key Hlt Hread. eapply Hlower; first exact Hlt.
      rewrite (proj1 (read_outside_slot header prefix old_key new_key null null (next :: unused)
        index ltac:(lia))). exact Hread.
Qed.

(** at an occupied destination, the next slot is the copy made by the
    previous iteration. The pointer store makes that copy visible *)
Lemma reader_view_prepare_occupied_slot state header prefix old_key new_key copied_ptr tail sentinel unused : (* {a well-formed view with an occupied destination, its copy in the next slot, and valid key order} prepare an occupied slot {the mask write and key write both preserve the old reader view and forward progress} *)
  let copied := ConcurrentFast.Record.mk old_key copied_ptr in
  let suffix := copied :: tail ++ sentinel :: unused in
  let predecessor := fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr') in
  let before := image_at_slot header prefix old_key copied_ptr suffix in
  let masked := image_at_slot header prefix old_key predecessor suffix in
  let after := image_at_slot header prefix new_key predecessor suffix in
  reader_view_wf state before ->
  predecessor ≠ null -> copied_ptr ≠ null -> predecessor ≠ copied_ptr ->
  sentinel.(ConcurrentFast.Record.Ptr') = null ->
  ~ In null (map DurabilityFast.Record.Ptr'
    (map durability_record (prefix ++ copied :: tail))) ->
  NoDup (header.(ConcurrentFast.Node.LeftmostPtr') :: map DurabilityFast.Record.Ptr'
    (map durability_record (prefix ++ copied :: tail))) ->
  (uint.Z new_key <= uint.Z old_key)%Z ->
  (forall index key, (index < length prefix)%nat -> read_key before index = Some key ->
    (uint.Z key <= uint.Z new_key)%Z) ->
  (reader_view_wf state masked /\ forward_insert_progress before masked) /\
  (reader_view_wf state after /\ forward_insert_progress masked after).
Proof.
  intros copied suffix predecessor before masked after Hbefore Hpred Hcopied Hdistinct Hsentinel
    Hnonnull Hunique Hdecrease Hlower.
  assert (Hmid : reader_view_wf state masked /\ forward_insert_progress before masked).
  {
    eapply reader_view_nonnull_pointer_store; [exact Hbefore | | exact Hpred | | | contradiction]. (* eapply uses reader_view_nonnull_pointer_store, which shows that a non-nil pointer store gives a valid next reader view and forward progress under its local conditions *)
    - pose proof (reader_view_represents _ _ Hbefore) as Hrep.
      unfold reader_image_represents in *. subst before masked suffix copied.
      rewrite /image_at_slot /image_with_records /= !map_app /= !map_app /= in Hrep |- *.
      rewrite !map_app /= in Hnonnull, Hunique.
      eapply (WriteDurability.recoverable_node_image_move_mask state (durability_header header) (* eapply uses WriteDurability.recoverable_node_image_move_mask, which shows that copying the predecessor pointer over the moved record masks one copy and leaves the old contents recoverable *)
        (map durability_record prefix) (map durability_record tail) (durability_record sentinel)
        (map durability_record unused) old_key copied_ptr); eauto; rewrite map_app /=; assumption.
    - intros Hread.
      destruct (read_next_slot header prefix old_key copied_ptr copied (tail ++ sentinel :: unused))
        as [_ Hptr].
      change (read_right_ptr before (S (length prefix)) = Some predecessor) in Hread.
      rewrite Hptr in Hread. change (Some copied_ptr = Some predecessor) in Hread. congruence.
    - right. right.
      destruct (read_next_slot header prefix old_key copied_ptr copied (tail ++ sentinel :: unused))
        as [Hkey Hptr].
      repeat split; try assumption. congruence.
  }
  split; first exact Hmid.
  eapply reader_view_key_store; first exact (proj1 Hmid). (* eapply uses reader_view_key_store, which shows that under the local ordering conditions, a key store in a nil or masked slot preserves the reader view and forward progress *)
  - right. split; [apply read_predecessor | exact Hdecrease]. (* apply uses read_predecessor, which shows that a slot's left pointer is the last pointer of its prefix or the header marker for an empty prefix *)
  - intros _ index key Hlt Hread. apply (Hlower index key Hlt).
    rewrite (proj1 (read_outside_slot header prefix old_key old_key copied_ptr predecessor suffix
      index ltac:(lia))). exact Hread.
Qed.

(** installing the fresh value pointer makes the prepared key visible.
    The exact next state is fixed by the abstract insert step *)
Lemma reader_view_publish_insert old new header prefix suffix sentinel unused key ptr : (* {a well-formed masked image and a fresh pointer for the specified successful insert} publish the pointer {the reader view represents the legal new state and advances the previous image} *)
  let predecessor := fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr') in
  let tail := suffix ++ sentinel :: unused in
  let before := image_at_slot header prefix key predecessor tail in
  let after := image_at_slot header prefix key ptr tail in
  reader_view_wf old before ->
  predecessor ≠ null ->
  WDFastSpec.state_wf new ->
  new.(WDFastSpec.node_capacity) = old.(WDFastSpec.node_capacity) ->
  new.(WDFastSpec.node_valid_pairs) =
    map (fun record => (record.(ConcurrentFast.Record.Key'), record.(ConcurrentFast.Record.Ptr')))
      (prefix ++ ConcurrentFast.Record.mk key ptr :: suffix) ->
  sentinel.(ConcurrentFast.Record.Ptr') = null -> ptr ≠ null ->
  ~ In null (map DurabilityFast.Record.Ptr' (map durability_record (prefix ++ suffix))) ->
  NoDup (header.(ConcurrentFast.Node.LeftmostPtr') ::
    map DurabilityFast.Record.Ptr' (map durability_record (prefix ++ suffix))) ->
  ptr ∉ (header.(ConcurrentFast.Node.LeftmostPtr') ::
    map DurabilityFast.Record.Ptr' (map durability_record (prefix ++ suffix))) ->
  reader_view_wf new after /\ forward_insert_progress before after.
Proof.
  intros predecessor tail before after Hbefore Hpred Hwf Hcapacity Hcontents Hsentinel Hnonnull
    Hnonzero Hunique Hfresh.
  eapply reader_view_nonnull_pointer_store; [exact Hbefore | | exact Hnonnull | | | contradiction]. (* eapply uses reader_view_nonnull_pointer_store, which shows that a non-nil pointer store gives a valid next reader view and forward progress under its local conditions *)
  - pose proof (reader_view_represents _ _ Hbefore) as Hrep.
    unfold reader_image_represents in *. subst after before tail.
    rewrite /image_at_slot /image_with_records /= !map_app /= !map_app /= in Hrep |- *.
    rewrite map_app in Hnonzero, Hunique, Hfresh.
    eapply (WriteDurability.recoverable_node_image_publish old new (durability_header header) (* eapply uses WriteDurability.recoverable_node_image_publish for the change from the old decoded contents to the new pair after publication *)
      (map durability_record prefix) (map durability_record suffix) (durability_record sentinel)
      (map durability_record unused) key ptr); eauto.
    rewrite Hcontents !map_app /= map_map.
    rewrite map_map. reflexivity.
  - destruct suffix as [|next suffix].
    + destruct (read_next_slot header prefix key predecessor sentinel unused) as [_ Hread]. (* destruct uses read_next_slot, which shows that the following slot yields its own key and right pointer and uses the chosen slot's pointer as its left pointer *)
      intros Hsame.
      change (read_right_ptr before (S (length prefix)) = Some ptr) in Hsame.
      rewrite Hread Hsentinel in Hsame. congruence.
    + destruct (read_next_slot header prefix key predecessor next (suffix ++ sentinel :: unused)) as [_ Hread].
      intros Hsame. apply Hfresh.
      change (read_right_ptr before (S (length prefix)) = Some ptr) in Hsame.
      rewrite map_app map_app /=. apply elem_of_cons. right. apply elem_of_app. right.
      rewrite Hread in Hsame. injection Hsame as <-. by left. (* injection derives equality of the arguments to the matching constructors *)
  - right. left. apply read_predecessor. (* apply uses read_predecessor, which shows that a slot's left pointer is the last pointer of its prefix or the header marker for an empty prefix *)
Qed.

From New.proof Require Import sync. (* use the Go synchronization package and its mutex proof rules *)

Local Lemma nth_error_eq_lookup {A} (records : list A) index : (* {any list and natural-number index} nth_error and stdpp lookup {both lookups agree} *)
  nth_error records index = records !! index.
Proof. revert index. induction records; intros [|index]; simpl; auto. Qed. (* induction and the index case split compare both lookup definitions on empty and nonempty lists *)

Definition forward_insert_entry (addr : loc) (state : WDFastSpec.State) (image : reader_image) : Prop := (* describe the reader image at an insertion boundary, with matching count, sentinel, slice length, and forward direction *)
  let header := image.(reader_header) in
  let count := length state.(WDFastSpec.node_valid_pairs) in
  state.(WDFastSpec.node_addr) = addr /\
  reader_view_wf state image /\
  sint.Z header.(ConcurrentFast.Node.Cnt') = Z.of_nat count /\
  read_right_ptr image count = Some null /\
  sint.Z header.(ConcurrentFast.Node.Records').(slice.len) = Z.of_nat (length image.(reader_records)) /\
  header.(ConcurrentFast.Node.SearchDirFlag') = W64 0.

Section ForwardInsertCall. (* prove insert entry with exclusive ownership of the reader image *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations and the Go mutex package used by this section *)
        {atomic_sem : atomic.Assumptions} {sync_sem : sync.Assumptions}.
Collection ForwardInsertSemantics := sem + fast_sem + atomic_sem + sync_sem. (* group the Go, FAST, atomic operation and mutex assumptions for this section *)
Local Set Default Proof Using "ForwardInsertSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition owns_forward_slots slots (records : list ConcurrentFast.Record.t) : iProp Σ := (* describe full ownership of every key and pointer in the record slice *)
  [∗ list] index ↦ record ∈ records,
    owns_record_words (slice_index_ref ConcurrentFast.Record.t (Z.of_nat index) slots)
      record.(ConcurrentFast.Record.Key') record.(ConcurrentFast.Record.Ptr').

Local Definition owns_forward_image addr (image : reader_image) : iProp Σ := (* describe full ownership of the node fields and record slots used by forward insertion *)
  let header := image.(reader_header) in
  let slots := header.(ConcurrentFast.Node.Records') in
  (addr.[ConcurrentFast.Node.t, "LeftmostPtr"] ↦ header.(ConcurrentFast.Node.LeftmostPtr') ∗
   addr.[ConcurrentFast.Node.t, "SiblingPtr"] ↦ header.(ConcurrentFast.Node.SiblingPtr') ∗
   addr.[ConcurrentFast.Node.t, "Records"] ↦ slots ∗
   addr.[ConcurrentFast.Node.t, "Cnt"] ↦ header.(ConcurrentFast.Node.Cnt') ∗
   addr.[ConcurrentFast.Node.t, "NodeCapacity"] ↦ header.(ConcurrentFast.Node.NodeCapacity') ∗
   addr.[ConcurrentFast.Node.t, "SearchDirFlag"] ↦ header.(ConcurrentFast.Node.SearchDirFlag') ∗
   owns_forward_slots slots image.(reader_records))%I.

Definition forward_insert_mutex_body addr marker (R : WDFastSpec.State -> iProp Σ) : iProp Σ := (* the mutex protects an entry image for the current state together with the caller-supplied state resource *)
  ∃ state image,
    ⌜forward_insert_entry addr state image ∧ image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') = marker⌝ ∗
    owns_forward_image addr image ∗ R state.

Definition forward_insert_mutex addr marker (R : WDFastSpec.State -> iProp Σ) : iProp Σ := (* connect the generated node's Go mutex to the forward insert image it protects *)
  is_Mutex addr.[ConcurrentFast.Node.t, "Lock"] (forward_insert_mutex_body addr marker R).

Local Definition concurrent_insert_after_sentinel_code : lang.goose_lang.expr := (* extract the generated insert code starting at the inserted flag after sentinel preparation *)
  ltac:(let body := eval unfold ConcurrentFast.FASTInsertⁱᵐᵖˡ in ConcurrentFast.FASTInsertⁱᵐᵖˡ in
    lazymatch body with
    | context[App (Rec BAnon (BNamed "inserted") ?rest) ?init] =>
        exact (App (Rec BAnon (BNamed "inserted") rest) init)
    end).

Definition concurrent_insert_after_sentinel (node_param key_param ptr_param : loc) : lang.goose_lang.expr := (* substitute the actual local variable locations into the code after sentinel preparation *)
  (exception_do (subst "node" (#node_param)%V
    (subst "key" (#key_param)%V (subst "ptr" (#ptr_param)%V concurrent_insert_after_sentinel_code))))%E.

Local Lemma wp_concurrent_cacheline_boundary (index : w64) : (* {a record index} recordAtCachelineBoundary {returns a Boolean} *)
  {{{ True }}} @! ConcurrentFast.recordAtCachelineBoundary #index
  {{{ (boundary : bool), RET #boundary; True }}}.
Proof.
  wp_start. wp_auto. (* wp_start enters the generated Go body and exposes its initial proof state *)
  iApply ("HΦ" $! (bool_decide (word.mods index (W64 4) = W64 0))). done. (* iApply passes the computed result and remaining resources to the postcondition *)
Qed.

Local Lemma wp_concurrent_flush (record : loc) : (* {no additional heap resources} clflushWithMfence {returns unit} *)
  {{{ True }}} @! ConcurrentFast.clflushWithMfence #record
  {{{ RET #(); True }}}.
Proof. wp_start. try wp_auto. by iApply "HΦ". Qed. (* wp_start and wp_auto reduce the modeled flush to its unit return *)

(** the entry contract covers the lock, direction check, capacity branch, and sentinel store. In an insert-only execution the counter
    starts at zero and the direction-change branch is unreachable *)
Lemma wp_FASTInsert_forward_entry addr marker (R : WDFastSpec.State -> iProp Σ) (* {initialized packages, the forward insert mutex, and full-node and prepared-node continuations} FASTInsert entry {returns false for a full node or reaches the prepared loop layout with the lock held} *)
    (G : iProp Σ) (key : w64) (ptr : loc) (Φ : lang.goose_lang.val -> iProp Σ) :
  is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗
    forward_insert_mutex addr marker R -∗ G -∗
  ((∀ state image, ⌜forward_insert_entry addr state image ∧
      length state.(WDFastSpec.node_valid_pairs) = state.(WDFastSpec.node_capacity)⌝ -∗
    G -∗ R state -∗ R state ∗ ▷ Φ #false) ∧
  (∀ (node_param key_param ptr_param : loc) state image,
    ⌜forward_insert_entry addr state image ∧
      image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') = marker ∧
      (length state.(WDFastSpec.node_valid_pairs) < state.(WDFastSpec.node_capacity))%nat⌝ -∗
    own_Mutex addr.[ConcurrentFast.Node.t, "Lock"] -∗ G -∗ R state -∗
    node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗ owns_forward_image addr image -∗
    WP concurrent_insert_after_sentinel node_param key_param ptr_param {{ Φ }})) -∗
  WP @! ConcurrentFast.FASTInsert #addr #key #ptr {{ Φ }}.
Proof.
  iIntros "(#Hatomic & #Hsync & #Hmutex) HG Hcases".
  wp_func_call. wp_call. wp_auto.
  iEval (unfold forward_insert_mutex) in "Hmutex".
  wp_apply (wp_Mutex__Lock with "[$Hsync $Hmutex]") as "(Hlocked & Hentry)". (* wp_apply uses wp_Mutex__Lock for mutex acquisition, obtaining the lock token and the resources it protects *)
  iDestruct "Hentry" as (state [header records]) "(%Hentry & Himage & HR)".
  destruct Hentry as ((Haddr & Hview & Hcount & Hsentinel & Hslice & Hdir) & Hmarker).
  cbn [reader_header reader_records] in Hcount, Hslice, Hdir.
  set (image := image_with_records header records).
  pose proof (reader_view_represents _ _ Hview) as Hrep.
  destruct Hrep as (Hwf & Hsibling & Hcapacity & Hlength & _).
  change (header.(ConcurrentFast.Node.SiblingPtr') = null) in Hsibling.
  change (sint.Z header.(ConcurrentFast.Node.NodeCapacity') =
    Z.of_nat state.(WDFastSpec.node_capacity)) in Hcapacity.
  rewrite length_map in Hlength. cbn [reader_records] in Hlength.
  pose proof Hwf as (_ & Hcap_bounds & Hused & _).
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots)".
  iEval (rewrite Hsibling) in "Hsibling".
  iEval (rewrite Hdir) in "Hdirection".
  wp_auto.
  destruct (bool_decide_reflect (* destruct turns the generated Boolean branch test into pure hypotheses for its two outcomes *)
    (sint.Z header.(ConcurrentFast.Node.Cnt') < sint.Z header.(ConcurrentFast.Node.NodeCapacity'))%Z)
    as [Hroom | Hfull_count].
  - iDestruct "Hcases" as "[_ Hloop]".
    wp_pure. wp_auto.
    set (count := length state.(WDFastSpec.node_valid_pairs)) in *.
    assert (Hroom_nat : (count < state.(WDFastSpec.node_capacity))%nat) by lia.
    assert (Hnext_word : sint.Z (word.add header.(ConcurrentFast.Node.Cnt') (W64 1)) =
      Z.of_nat (S count)) by word.
    unfold read_right_ptr in Hsentinel. cbn [reader_records] in Hsentinel.
    rewrite nth_error_eq_lookup in Hsentinel.
    destruct (records !! count) as [sentinel|] eqn:Hsource; last discriminate. (* destruct separates the record returned by lookup from the missing-index case *)
    assert (Hnil : sentinel.(ConcurrentFast.Record.Ptr') = null) by (by injection Hsentinel).
    destruct (proj2 (lookup_lt_is_Some records (S count)) ltac:(lia)) as (next & Hnext).
    assert (Hnext_nil : next.(ConcurrentFast.Record.Ptr') = null).
    {
      eapply (reader_view_nil_suffix _ _ Hview count (S count)); [lia | |].
      - unfold read_right_ptr. cbn [reader_records]. by rewrite nth_error_eq_lookup Hsource.
      - unfold read_right_ptr. cbn [reader_records]. by rewrite nth_error_eq_lookup Hnext.
    }
    assert (Hentry : forward_insert_entry addr state image).
    {
      unfold forward_insert_entry. cbn [image image_with_records reader_header reader_records].
      refine (conj Haddr (conj Hview (conj Hcount (conj _ (conj Hslice Hdir))))).
      unfold read_right_ptr. cbn [reader_records]. by rewrite nth_error_eq_lookup Hsource.
    }
    iEval (unfold owns_forward_slots) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hsource with "Hslots") as "([Hsource_key Hsource_ptr] & Hput)". (* iDestruct uses big_sepL_lookup_acc for access to one record in the separating conjunction, with a way to rebuild it *)
    iEval (rewrite Hnil) in "Hsource_ptr".
    rewrite Hnext_word decide_True; last lia.
    wp_auto.
    rewrite Hcount decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[Hsource_key Hsource_ptr]") as "Hslots".
    { rewrite /owns_record_words Hnil. iFrame. }
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hnext with "Hslots") as "([Hnext_key Hnext_ptr] & Hput)".
    iEval (rewrite Hnext_nil) in "Hnext_ptr".
    wp_apply (wp_concurrent_store_ptr with "[$Hatomic $Hnext_ptr]") as "Hnext_ptr" --no-auto. (* wp_apply uses wp_concurrent_store_ptr, which shows that the atomic pointer store replaces the old pointer at the target address *)
    iDestruct ("Hput" with "[Hnext_key Hnext_ptr]") as "Hslots".
    { rewrite /owns_record_words Hnext_nil. iFrame. }
    wp_pures.
    wp_apply (wp_concurrent_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_concurrent_insert_fence for the modeled fence step between atomic record accesses *)
    wp_auto.
    wp_apply (wp_concurrent_cacheline_boundary with "[//]") as (boundary) "_" --no-auto. (* wp_apply uses wp_concurrent_cacheline_boundary for the cache-line boundary test on the record index *)
    wp_bind (if: #boundary then _ else _)%E. (* wp_bind isolates the conditional cache-line flush so the surrounding code can be handled afterward *)
    set (after_flush := (λ result : lang.goose_lang.val,
      ⌜result = execute_val⌝ ∗ node_ptr ↦ addr ∗
      addr.[ConcurrentFast.Node.t, "Cnt"] ↦ header.(ConcurrentFast.Node.Cnt') ∗
      addr.[ConcurrentFast.Node.t, "Records"] ↦ header.(ConcurrentFast.Node.Records'))%I).
    iApply (wp_wand _ _ _ after_flush with "[node Hcount Hdescriptor]"). (* iApply with wp_wand keeps the prepared node image available across the optional flush *)
    + destruct boundary.
      * wp_auto. rewrite Hnext_word decide_True; last lia.
        wp_pures. wp_apply (wp_concurrent_flush with "[//]") --no-auto. (* wp_apply uses wp_concurrent_flush for the modeled cache-line flush on the selected record *)
        wp_pures. subst after_flush. by iFrame.
      * wp_pures. subst after_flush. by iFrame.
    + iIntros (result) "(-> & Hnode & Hcount & Hdescriptor)".
      iSpecialize ("Hloop" $! node_ptr key_ptr ptr_ptr state image
        with "[] Hlocked HG HR [$Hnode $key $ptr Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots]").
      { iPureIntro. exact (conj Hentry (conj Hmarker Hroom_nat)). }
      { rewrite /owns_forward_image /image /= Hsibling Hdir. iFrame. }
      do 3 wp_pure.
      iExact "Hloop".
  - iDestruct "Hcases" as "[Hfull _]".
    assert (Hentry : forward_insert_entry addr state image).
    { exact (conj Haddr (conj Hview (conj Hcount (conj Hsentinel (conj Hslice Hdir))))). }
    iDestruct ("Hfull" $! state image with "[] HG HR") as "[HR Hpost]".
    { iPureIntro. split; [exact Hentry | lia]. }
    wp_pure. wp_auto.
    wp_apply (wp_Mutex__Unlock with (* wp_apply uses wp_Mutex__Unlock for mutex release, returning the protected resources to the mutex *)
      "[$Hsync $Hmutex $Hlocked Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots HR]") --no-auto.
    {
      iExists state, image. iFrame "HR". iSplit.
      - iPureIntro. exact (conj Hentry Hmarker).
      - rewrite /owns_forward_image /image /= Hsibling Hdir. iFrame.
    }
    wp_auto. iExact "Hpost".
Qed.
End ForwardInsertCall.

(** the existing durability loop layout also describes the records after
    each complete helper call. Only the order of the two internal stores
    differs at the nil destination *)
Local Definition forward_loop_records prefix shifted sentinel next unused : list ConcurrentFast.Record.t := (* lay out the untouched prefix, the destination slot, the shifted records, and the remaining slots *)
  prefix ++ hd sentinel shifted :: shifted ++ next :: unused.

Local Lemma project_forward_loop_records prefix shifted sentinel next unused : (* {a concurrent insertion-loop record layout} project to durability record types {the result is the corresponding durability-loop layout} *)
  map durability_record (forward_loop_records prefix shifted sentinel next unused) =
  WriteDurability.insert_loop_records (map durability_record prefix) (map durability_record shifted)
    (durability_record sentinel) (durability_record next) (map durability_record unused).
Proof.
  unfold forward_loop_records, WriteDurability.insert_loop_records. (* unfold exposes the concrete conditions in forward_loop_records *)
  rewrite map_app /= map_app. destruct shifted; reflexivity. (* rewrite substitutes the established equality into the goal or hypotheses *)
Qed.

Local Definition forward_loop_ready state header original sentinel next unused : Prop := (* use the durability loop-entry conditions on the projected concurrent image *)
  WriteDurability.insert_ready state (durability_header header) (map durability_record original)
    (durability_record sentinel) (durability_record next) (map durability_record unused).

Local Definition forward_loop_head state header original prefix shifted sentinel next unused key i : Prop := (* use the durability loop invariant on the projected concurrent image *)
  WriteDurability.insert_loop_head state (durability_header header) (map durability_record original)
    (map durability_record prefix) (map durability_record shifted)
    (durability_record sentinel) (durability_record next) (map durability_record unused) key i /\
  reader_view_wf state (image_with_records header (forward_loop_records prefix shifted sentinel next unused)).

Local Lemma durability_records_inj (a b : list ConcurrentFast.Record.t) : (* {two concurrent record lists with equal durability projections} durability_record projection {the original record lists are equal} *)
  map durability_record a = map durability_record b -> a = b.
Proof.
  revert b. induction a as [|[key ptr] a IH]; intros [|[other_key other_ptr] b] H; try discriminate. (* induction and constructor injectivity recover the original record list from its projection *)
  - reflexivity.
  - injection H as -> -> Hrest. f_equal. exact (IH _ Hrest). (* injection derives equality of the arguments to the matching constructors *)
Qed.

Local Lemma forward_predecessor_in_prefix header prefix : (* {a marker and a prefix of the record list} find the predecessor pointer {the pointer occurs in the list of the marker and the prefix pointers} *)
  fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr') ∈
  header.(ConcurrentFast.Node.LeftmostPtr') ::
    map DurabilityFast.Record.Ptr' (map durability_record prefix).
Proof.
  induction prefix as [|record prefix IH] using rev_ind. (* reverse list induction shows that the last pointer is present in the marker-and-prefix list *)
  - by left.
  - rewrite map_app fold_left_app /= map_app. right. apply elem_of_app. by right; left.
Qed.

Local Lemma forward_prepare_slot old header original prefix shifted sentinel next unused key i write_key : (* {an insert-ready layout, a valid loop head, and a key satisfying the neighboring order bounds} prepare the target slot {both store images represent the old state and each advances the preceding image} *)
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original prefix shifted sentinel next unused key i ->
  let dst := hd sentinel shifted in
  let suffix := shifted ++ next :: unused in
  let before := image_at_slot header prefix dst.(ConcurrentFast.Record.Key') dst.(ConcurrentFast.Record.Ptr') suffix in
  let predecessor := fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr') in
  let middle :=
    if decide (dst.(ConcurrentFast.Record.Ptr') = null)
    then image_at_slot header prefix write_key null suffix
    else image_at_slot header prefix dst.(ConcurrentFast.Record.Key') predecessor suffix in
  let after := image_at_slot header prefix write_key predecessor suffix in
  (forall index other, (index < length prefix)%nat -> read_key before index = Some other ->
    (uint.Z other <= uint.Z write_key)%Z) ->
  (dst.(ConcurrentFast.Record.Ptr') ≠ null ->
    (uint.Z write_key <= uint.Z dst.(ConcurrentFast.Record.Key'))%Z) ->
  (reader_view_wf old middle /\ forward_insert_progress before middle) /\
  (reader_view_wf old after /\ forward_insert_progress middle after).
Proof.
  intros Hready [Hloop Hview] dst suffix before predecessor middle after Hlower Hupper.
  pose proof Hloop as (Hlayout & _ & _).
  pose proof Hready as (_ & _ & _ & _ & Hnil & Hnext & Hnonnull & Hunique & Hmarker & _).
  rewrite Hlayout in Hnonnull, Hunique.
  pose proof (forward_predecessor_in_prefix header prefix) as Hmember. (* pose proof uses forward_predecessor_in_prefix, which shows that the destination slot's predecessor pointer comes from the header marker or its prefix *)
  assert (Hpred : predecessor ≠ null).
  {
    intros Hzero. rewrite -Hzero in Hnonnull.
    apply elem_of_cons in Hmember as [Hsame|Hin].
    - apply Hmarker. change (predecessor = header.(ConcurrentFast.Node.LeftmostPtr')) in Hsame.
      change (header.(ConcurrentFast.Node.LeftmostPtr') = null). congruence.
    - apply Hnonnull. rewrite map_app List.in_app_iff. left. by apply list_elem_of_In.
  }
  destruct shifted as [|[copied_key copied_ptr] tail].
  - rewrite app_nil_r in Hunique, Hnonnull.
    destruct sentinel as [old_key old_ptr].
    change (old_ptr = null) in Hnil. subst old_ptr.
    exact (reader_view_prepare_nil_slot old header prefix old_key write_key next unused
      Hview Hnext Hpred Hnonnull Hunique Hlower).
  - change (¬ In null (map DurabilityFast.Record.Ptr' (map durability_record prefix ++
      durability_record (ConcurrentFast.Record.mk copied_key copied_ptr) :: map durability_record tail))) in Hnonnull.
    assert (Hcopied : copied_ptr ≠ null).
    { intros ->. apply Hnonnull. rewrite map_app List.in_app_iff /=; auto. }
    assert (Hdistinct : predecessor ≠ copied_ptr).
    {
      intros Heq. rewrite map_app in Hunique.
      change (NoDup ((header.(ConcurrentFast.Node.LeftmostPtr') ::
        map DurabilityFast.Record.Ptr' (map durability_record prefix)) ++
        copied_ptr :: map DurabilityFast.Record.Ptr' (map durability_record tail))) in Hunique.
      apply stdpp.list_relations.list.NoDup_app in Hunique as (_ & Hdisjoint & _). (* apply uses stdpp.list_relations.list.NoDup_app for the distinctness conditions for each part and across the concatenation *)
      apply (Hdisjoint predecessor Hmember). rewrite Heq. by left.
    }
    subst middle after before dst suffix. cbn [hd app ConcurrentFast.Record.Key' ConcurrentFast.Record.Ptr'].
    rewrite decide_False; last exact Hcopied.
    eapply reader_view_prepare_occupied_slot; try assumption. (* eapply uses reader_view_prepare_occupied_slot, which shows that preparing an occupied slot with a copied neighbor preserves the old reader view through both writes *)
    + by rewrite map_app.
    + by rewrite map_app.
    + exact (Hupper Hcopied).
Qed.

Inductive forward_prepare_site := ForwardShift | ForwardInsertAfter | ForwardInsertFront. (* name the three places where the generated writer prepares a slot *)

Section ForwardPrepareSites. (* identify the generated preparation calls and prove their heap effects *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ForwardSiteSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ForwardSiteSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Ltac find_prepare_call accept := (* find a generated preparation call and expose its destination, predecessor, and key operands *)
  let body := eval unfold ConcurrentFast.FASTInsertⁱᵐᵖˡ in ConcurrentFast.FASTInsertⁱᵐᵖˡ in
  match body with
  | context[App (Rec BAnon ?a0 (App (Rec BAnon ?a1
      (App (Rec BAnon ?a2 (App (App (App ?fn ?v0) ?v1) ?v2)) ?key)) ?pred)) ?dst] =>
    lazymatch fn with context[@ConcurrentFast.writeInsertKeyAndMask _ _] =>
      let fragment := constr:(App (Rec BAnon a0 (App (Rec BAnon a1
        (App (Rec BAnon a2 (App (App (App fn v0) v1) v2)) key)) pred)) dst) in
      accept dst pred key fragment
    end
  end.

Local Definition forward_prepare_code (site : forward_prepare_site) : lang.goose_lang.expr := (* extract the preparation call for a shift, an insertion after a record, or an insertion at the front *)
  match site with
  | ForwardShift => ltac:(find_prepare_call ltac:(fun dst pred key fragment =>
      lazymatch key with context[Var "i"] => exact fragment end))
  | ForwardInsertAfter => ltac:(find_prepare_call ltac:(fun dst pred key fragment =>
      lazymatch pred with context[Var "i"] =>
        lazymatch key with context[Var "key"] => exact fragment end
      end))
  | ForwardInsertFront => ltac:(find_prepare_call ltac:(fun dst pred key fragment =>
      lazymatch pred with context["LeftmostPtr"%go] => exact fragment end))
  end.

Local Definition forward_prepare_expr site (node_param index_param key_param : loc) : lang.goose_lang.expr := (* substitute the current node, index, and key parameter locations into a preparation call *)
  subst "node" (#node_param)%V (subst "i" (#index_param)%V
    (subst "key" (#key_param)%V (forward_prepare_code site))).

Local Definition forward_prepare_locals site node_param index_param key_param (* describe the local variables required by each preparation call site *)
    (addr : loc) (i key : w64) : iProp Σ :=
  (node_param ↦ addr ∗
    match site with
    | ForwardShift => index_param ↦ i
    | ForwardInsertAfter => index_param ↦ i ∗ key_param ↦ key
    | ForwardInsertFront => key_param ↦ key
    end)%I.

Local Definition forward_prepare_values site header (records : list ConcurrentFast.Record.t) index key : (* compute the destination index, mask pointer, and key passed to the preparation helper *)
    option (nat * loc * w64) :=
  match site with
  | ForwardShift => option_map (fun record => (S index, record.(ConcurrentFast.Record.Ptr'),
        record.(ConcurrentFast.Record.Key'))) (records !! index)
  | ForwardInsertAfter => option_map (fun record => (S index, record.(ConcurrentFast.Record.Ptr'), key))
        (records !! index)
  | ForwardInsertFront => Some (O, header.(ConcurrentFast.Node.LeftmostPtr'), key)
  end.

Local Definition forward_prepare_bounds site header index (i : w64) : Prop := (* state the bounds and index arithmetic needed at the preparation sites *)
  let len := sint.Z header.(ConcurrentFast.Node.Records').(slice.len) in
  match site with
  | ForwardShift | ForwardInsertAfter => sint.Z i = Z.of_nat index /\
      sint.Z (word.add i (W64 1)) = Z.of_nat (S index) /\ (Z.of_nat (S index) < len)%Z
  | ForwardInsertFront => (0 < len)%Z
  end.

Local Lemma wp_FASTInsert_prepare_operands site node_param index_param key_param addr header records (* {valid preparation indices and operands plus ownership of the image and locals} evaluate the preparation operands {reaches the resolved helper call with the specified destination, predecessor, and key} *)
    index (i key : w64) dst_index predecessor written_key (Φ : goose_lang.val -> iProp Σ) :
  forward_prepare_bounds site header index i ->
  forward_prepare_values site header records index key = Some (dst_index, predecessor, written_key) ->
  let locals := forward_prepare_locals site node_param index_param key_param addr i key in
  let image := image_with_records header records in
  locals ∗ owns_forward_image addr image -∗
  (locals ∗ owns_forward_image addr image -∗
    WP @! ConcurrentFast.writeInsertKeyAndMask
      #(slice_index_ref ConcurrentFast.Record.t (Z.of_nat dst_index) header.(ConcurrentFast.Node.Records'))
      #predecessor #written_key {{ Φ }}) -∗
  WP forward_prepare_expr site node_param index_param key_param {{ Φ }}.
Proof.
  intros Hbounds Hvalues locals image.
  assert (Hzero : sint.Z (W64 0) = 0%Z) by reflexivity.
  iIntros "(Hlocals & Himage) Hwrite".
  destruct site; (* destruct specializes the operands and safety conditions to each generated store site *)
    cbn [forward_prepare_bounds forward_prepare_values] in Hbounds, Hvalues;
    rewrite /forward_prepare_expr /forward_prepare_code /=;
    iDestruct "Hlocals" as "(Hnode & Hlocals)";
    iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots)".
  - destruct Hbounds as (Hindex & Hnext & Hlen).
    destruct (records !! index) as [record|] eqn:Hlookup; last discriminate. (* destruct separates the record returned by lookup from the missing-index case *)
    injection Hvalues as <- <- <-. (* injection derives equality of the arguments to the matching constructors *)
    iEval (unfold owns_forward_slots, image) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([Hsource_key Hsource_ptr] & Hput)". (* iDestruct uses big_sepL_lookup_acc for access to one record in the separating conjunction, with a way to rebuild it *)
    wp_auto. rewrite Hnext decide_True; last lia.
    wp_auto. rewrite Hindex decide_True; last lia.
    wp_auto.
    rewrite Hindex decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[$Hsource_key $Hsource_ptr]") as "Hslots".
    iApply "Hwrite". subst locals image. rewrite /forward_prepare_locals /owns_forward_image /=.
    by iFrame.
  - destruct Hbounds as (Hindex & Hnext & Hlen).
    destruct (records !! index) as [record|] eqn:Hlookup; last discriminate.
    injection Hvalues as <- <- <-.
    iDestruct "Hlocals" as "(Hindex & Hkey)".
    iEval (unfold owns_forward_slots, image) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([Hsource_key Hsource_ptr] & Hput)".
    wp_auto. rewrite Hnext decide_True; last lia.
    wp_auto. rewrite Hindex decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[$Hsource_key $Hsource_ptr]") as "Hslots".
    iApply "Hwrite". subst locals image. rewrite /forward_prepare_locals /owns_forward_image /=.
    by iFrame.
  - injection Hvalues as <- <- <-.
    wp_auto. rewrite Hzero decide_True; last lia.
    wp_auto.
    iApply "Hwrite". subst locals image. rewrite /forward_prepare_locals /owns_forward_image /=.
    by iFrame.
Qed.

Local Lemma wp_FASTInsert_prepare_store site node_param index_param key_param addr (* {owned image and locals with valid operands for the target slot} generated preparation helper call {returns ownership with the requested key and mask pointer in the destination} *)
    header prefix suffix index (i key old_key written_key : w64) old_ptr predecessor :
  forward_prepare_bounds site header index i ->
  forward_prepare_values site header (prefix ++ ConcurrentFast.Record.mk old_key old_ptr :: suffix)
    index key = Some (length prefix, predecessor, written_key) ->
  let locals := forward_prepare_locals site node_param index_param key_param addr i key in
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ locals ∗
      owns_forward_image addr (image_at_slot header prefix old_key old_ptr suffix) }}}
    forward_prepare_expr site node_param index_param key_param
  {{{ RET #(); locals ∗ owns_forward_image addr (image_at_slot header prefix written_key predecessor suffix) }}}.
Proof.
  intros Hbounds Hvalues locals.
  iIntros (Φ) "(#Hatomic & Hlocals & Himage) HΦ".
  iApply (wp_FASTInsert_prepare_operands with "[$Hlocals $Himage]"); [exact Hbounds | exact Hvalues |]. (* iApply uses wp_FASTInsert_prepare_operands for evaluation of the slot, predecessor pointer, and key passed to the helper *)
  iIntros "(Hlocals & Himage)".
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots)".
  assert (Hlookup :
    (prefix ++ ConcurrentFast.Record.mk old_key old_ptr :: suffix) !! length prefix =
       Some (ConcurrentFast.Record.mk old_key old_ptr)) by (apply list_lookup_middle; reflexivity).
  iEval (unfold owns_forward_slots; cbn [image_at_slot image_with_records reader_records reader_header]) in "Hslots".
  iDestruct (big_sepL_insert_acc _ _ _ _ Hlookup with "Hslots") as "(Hword & Hput)". (* iDestruct uses big_sepL_insert_acc for access to the target record and a way to rebuild ownership after replacing it *)
  iApply (wp_writeInsertKeyAndMask_words with "[$Hatomic $Hword]"). (* iApply uses wp_writeInsertKeyAndMask_words, which shows that the generated preparation helper writes the new key and the supplied mask pointer *)
  iNext. iIntros "Hword".
  iSpecialize ("Hput" $! (ConcurrentFast.Record.mk written_key predecessor) with "Hword").
  iApply "HΦ". rewrite /owns_forward_image /owns_forward_slots /image_at_slot /image_with_records /=.
  rewrite insert_app_r_alt; last lia. rewrite Nat.sub_diag /=. iFrame.
Qed.
End ForwardPrepareSites.

Section ForwardPublishSites. (* identify and prove the generated pointer publication and count stores *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ForwardPublishSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ForwardPublishSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Ltac find_published_pointer accept := (* find the generated pointer store that takes the new binding's pointer as its value *)
  let body := eval unfold ConcurrentFast.FASTInsertⁱᵐᵖˡ in ConcurrentFast.FASTInsertⁱᵐᵖˡ in
  match body with
  | context[App (Rec BAnon ?a0 (App (Rec BAnon ?a1 (App (App ?fn ?v0) ?v1)) ?src)) ?dst] =>
    lazymatch fn with context[@atomic.StorePointer _ _] =>
      lazymatch src with context[Var "ptr"] =>
        let fragment := constr:(App (Rec BAnon a0 (App (Rec BAnon a1 (App (App fn v0) v1)) src)) dst) in
        accept dst fragment
      end
    end
  end.

Local Definition forward_publish_code (front : bool) : lang.goose_lang.expr := (* select the publication store at the front or inside the insertion loop *)
  if front then
    ltac:(find_published_pointer ltac:(fun dst fragment =>
      lazymatch dst with context[(#(W64 0))%E] => exact fragment end))
  else
    ltac:(find_published_pointer ltac:(fun dst fragment =>
      lazymatch dst with context[Var "i"] => exact fragment end)).

Local Definition forward_publish_expr front (node_param index_param ptr_param : loc) : lang.goose_lang.expr := (* substitute the node, index, and pointer parameter locations into the publication store *)
  subst "node" (#node_param)%V (subst "i" (#index_param)%V
    (subst "ptr" (#ptr_param)%V (forward_publish_code front))).

Local Definition forward_publish_locals front node_param index_param ptr_param (addr ptr : loc) (i : w64) : iProp Σ := (* describe the owned locals needed to evaluate the publication store *)
  (node_param ↦ addr ∗ ptr_param ↦ ptr ∗ if front : bool then True else index_param ↦ i)%I.

Local Lemma wp_FASTInsert_publish_store front node_param index_param ptr_param addr (* {owned slot and locals, valid index, and a new pointer} generated publication store {returns the image with that pointer in the selected slot} *)
    header prefix suffix (i key : w64) old_ptr ptr :
  let slots := header.(ConcurrentFast.Node.Records') in
  (if front : bool then length prefix = O
    else sint.Z (word.add i (W64 1)) = Z.of_nat (length prefix)) ->
  (Z.of_nat (length prefix) < sint.Z slots.(slice.len))%Z ->
  let locals := forward_publish_locals front node_param index_param ptr_param addr ptr i in
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ locals ∗
      owns_forward_image addr (image_at_slot header prefix key old_ptr suffix) }}}
    forward_publish_expr front node_param index_param ptr_param
  {{{ RET #(); locals ∗ owns_forward_image addr (image_at_slot header prefix key ptr suffix) }}}.
Proof.
  intros slots Hindex Hbound locals. subst slots.
  assert (Hlookup :
    (prefix ++ ConcurrentFast.Record.mk key old_ptr :: suffix) !! length prefix =
       Some (ConcurrentFast.Record.mk key old_ptr)) by (apply list_lookup_middle; reflexivity).
  iIntros (Φ) "(#Hatomic & (Hnode & Hptr & Hindex) & Himage) HΦ".
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots)".
  iEval (unfold owns_forward_slots; cbn [image_at_slot image_with_records reader_records reader_header]) in "Hslots".
  iDestruct (big_sepL_insert_acc _ _ _ _ Hlookup with "Hslots") as "([Hdst_key Hdst_ptr] & Hput)". (* iDestruct uses big_sepL_insert_acc for access to the target record and a way to rebuild ownership after replacing it *)
  assert (Hzero : sint.Z (W64 0) = 0%Z) by reflexivity.
  assert (Hresolve :
      (if front then sint.Z (W64 0) else sint.Z (word.add i (W64 1))) =
      Z.of_nat (length prefix)) by (destruct front; simpl in Hindex; [rewrite Hzero Hindex; reflexivity |exact Hindex]).
  destruct front;
    rewrite /forward_publish_expr /forward_publish_code /=;
    wp_auto; rewrite Hresolve decide_True; try lia;
    try wp_auto;
    wp_apply (wp_concurrent_store_ptr with "[$Hatomic $Hdst_ptr]") as "Hdst_ptr" --no-auto; (* wp_apply uses wp_concurrent_store_ptr, which shows that the atomic pointer store replaces the old pointer at the target address *)
    iSpecialize ("Hput" $! (ConcurrentFast.Record.mk key ptr) with "[$Hdst_key $Hdst_ptr]");
    iApply "HΦ";
    rewrite /owns_forward_image /owns_forward_slots /image_at_slot /image_with_records /=;
    rewrite insert_app_r_alt; try lia;
    rewrite Nat.sub_diag /=; iFrame.
Qed.

Local Definition forward_count_code : lang.goose_lang.expr := (* extract the atomic count update from the generated insert call *)
  ltac:(let body := eval unfold ConcurrentFast.FASTInsertⁱᵐᵖˡ in ConcurrentFast.FASTInsertⁱᵐᵖˡ in
    match body with
    | context[App (Rec BAnon ?a0 (App (Rec BAnon ?a1 (App (App ?fn ?v0) ?v1)) ?delta)) ?dst] =>
        lazymatch fn with context[@atomic.AddInt64 _ _] =>
          exact (App (Rec BAnon a0 (App (Rec BAnon a1 (App (App fn v0) v1)) delta)) dst)
        end
    end).

Local Definition forward_count_expr (node_param : loc) : lang.goose_lang.expr := (* substitute the current node parameter location into the count update *)
  subst "node" (#node_param)%V forward_count_code.

Lemma wp_FASTInsert_forward_count node_param addr state image : (* {an owned well-formed reader image and initialized atomics} generated count update {returns the new count and preserves the reader view and forward progress} *)
  reader_view_wf state image ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ node_param ↦ addr ∗ owns_forward_image addr image }}}
    forward_count_expr node_param
  {{{ RET #(word.add image.(reader_header).(ConcurrentFast.Node.Cnt') (W64 1));
      node_param ↦ addr ∗ owns_forward_image addr (reader_add_count image) ∗
      ⌜reader_view_wf state (reader_add_count image) /\ forward_insert_progress image (reader_add_count image)⌝ }}}.
Proof.
  intros Hview.
  iIntros (Φ) "(#Hatomic & Hnode & Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots) HΦ".
  rewrite /forward_count_expr /forward_count_code /=.
  wp_auto. wp_apply wp_AddInt64. (* wp_apply uses wp_AddInt64 for the atomic signed addition, exposing the updated value and cell ownership *)
  iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>". (* iApply uses fupd_mask_intro for the mask change required by the atomic rule, with a token to restore the mask *)
  iExists image.(reader_header).(ConcurrentFast.Node.Cnt'). iFrame "Hcount". iIntros "Hcount".
  iMod "Hmask" as "_". iModIntro. iApply "HΦ".
  rewrite /owns_forward_image /reader_add_count /image_with_records /=.
  iFrame. iPureIntro. by apply reader_view_count_store. (* apply uses reader_view_count_store, which shows that changing only the count preserves the reader view and satisfies forward progress *)
Qed.
End ForwardPublishSites.

Local Lemma forward_entry_loop_ready addr state header records : (* {a valid forward insert-entry image with spare abstract capacity} prepare the insert loop {the layout supplies the original entries, current sentinel, and a spare slot} *)
  forward_insert_entry addr state (image_with_records header records) ->
  (length state.(WDFastSpec.node_valid_pairs) < state.(WDFastSpec.node_capacity))%nat ->
  exists original sentinel next unused,
    records = original ++ sentinel :: next :: unused /\
    forward_loop_ready state header original sentinel next unused.
Proof.
  intros (Haddr & Hview & Hcount & Hsentinel & Hslice & Hdir) Hroom.
  pose proof (reader_view_represents _ _ Hview) as Hrep.
  assert (Hclean : WDFastSpec.clean_node_image state (durability_header header) (map durability_record records)).
  {
    split; first exact Hrep. split; first exact Hcount.
    unfold read_right_ptr in Hsentinel. cbn [image_with_records reader_records] in Hsentinel.
    rewrite nth_error_map.
    destruct (nth_error records (length state.(WDFastSpec.node_valid_pairs))) as [sentinel|]; (* destruct separates the record returned by lookup from the missing-index case *)
      last discriminate.
    exists (durability_record sentinel). simpl in Hsentinel. split; first reflexivity.
    by injection Hsentinel. (* injection derives equality of the arguments to the matching constructors *)
  }
  destruct (WriteDurability.clean_entry_layout _ _ _ Hclean)
    as (original & sentinel & unused & Hlayout & Hlen & Hnil & Hnonnull & Hunique).
  assert (Hlayout_rep : WDFastSpec.recoverable_node_image state (durability_header header)
    (original ++ sentinel :: unused)) by (rewrite <- Hlayout; exact (proj1 Hclean)).
  destruct (WriteDurability.prepare_insert_has_spare state (durability_header header)
      original sentinel unused Hlayout_rep Hlen Hroom) as (next & unused' & ->).
  destruct (fmap_app_inv durability_record _ _ _ Hlayout) as (original' & rest & -> & Hrest & ->).
  destruct (fmap_cons_inv durability_record _ _ _ (eq_sym Hrest)) as (sentinel' & tail & -> & Htail & ->).
  destruct (fmap_cons_inv durability_record _ _ _ (eq_sym Htail)) as (next' & spare & -> & -> & ->).
  exists original', sentinel', next', spare. split; first reflexivity.
  unfold forward_loop_ready, WriteDurability.insert_ready.
  unfold reader_image_represents in Hrep.
  cbn [image_with_records reader_header reader_records] in Hrep, Hslice, Hcount.
  rewrite map_app /= in Hrep.
  assert (Hnext_nil : next'.(ConcurrentFast.Record.Ptr') = null).
  {
    eapply (reader_view_nil_suffix _ _ Hview (length original') (S (length original'))); first lia.
    - unfold read_right_ptr. cbn [image_with_records reader_records].
      rewrite nth_error_app2; last lia. rewrite Nat.sub_diag. (* rewrite uses nth_error_app2 for the lookup rule for the suffix, subtracting the prefix length from the index *)
      exact (f_equal Some Hnil).
    - unfold read_right_ptr. cbn [image_with_records reader_records].
      rewrite nth_error_app2; last lia.
      replace (S (length original') - length original')%nat with 1%nat by lia.
      reflexivity.
  }
  assert (Hlen' : length original' = length state.(WDFastSpec.node_valid_pairs)).
  { by rewrite length_fmap in Hlen. }
  repeat first [assumption | reflexivity | split].
  - by rewrite Hlen.
  - by rewrite Hlen Hcount.
  - exact (reader_view_marker _ _ Hview).
  - cbn [durability_header DurabilityFast.Node.Records'].
    by rewrite Hslice !length_app /= !length_map.
Qed.

Local Lemma forward_loop_source state header original prefix source shifted sentinel next unused key i : (* {an insert-ready original layout and a loop-head image at the source record} inspect the source slot {the source pointer is non-nil, the source index finds that record, and its successor is in bounds} *)
  forward_loop_ready state header original sentinel next unused ->
  forward_loop_head state header original (prefix ++ [source]) shifted sentinel next unused key i ->
  source.(ConcurrentFast.Record.Ptr') ≠ null /\
  (forward_loop_records (prefix ++ [source]) shifted sentinel next unused) !! length prefix = Some source /\
  sint.Z i = Z.of_nat (length prefix) /\
  sint.Z (word.add i (W64 1)) = Z.of_nat (S (length prefix)) /\
  (Z.of_nat (S (length prefix)) < sint.Z header.(ConcurrentFast.Node.Records').(slice.len))%Z.
Proof.
  intros Hready [Hloop Hview].
  destruct (WriteDurability.insert_loop_ready_bounds _ _ _ _ _ _ _ _ _ _ Hready Hloop)
    as (_ & Hnext & Hbound).
  pose proof Hloop as (_ & _ & Hi & _).
  pose proof (proj1 Hloop) as Hlayout. rewrite map_app /= in Hlayout.
  destruct (WriteDurability.insert_loop_active_pointer _ _ _ (map durability_record prefix)
    (durability_record source) _ _ _ _ Hready Hlayout) as [Hsource _].
  rewrite !length_map length_app /= in Hnext, Hbound, Hi.
  repeat split.
  - exact Hsource.
  - unfold forward_loop_records. rewrite <- app_assoc. by apply list_lookup_middle. (* rewrite and apply locate the source record directly after the untouched prefix *)
  - lia.
  - lia.
  - lia.
Qed.

Local Lemma forward_keys_below_source state header prefix source dst suffix (write_key : w64) : (* {a well-formed view, an occupied source, and its key at most the proposed write key} key bounds through the source {each key through the source is at most the proposed write key} *)
  let before := image_at_slot header (prefix ++ [source])
    dst.(ConcurrentFast.Record.Key') dst.(ConcurrentFast.Record.Ptr') suffix in
  reader_view_wf state before ->
  source.(ConcurrentFast.Record.Ptr') ≠ null ->
  (uint.Z source.(ConcurrentFast.Record.Key') <= uint.Z write_key)%Z ->
  forall index other, (index < length (prefix ++ [source]))%nat ->
    read_key before index = Some other -> (uint.Z other <= uint.Z write_key)%Z.
Proof.
  intros before Hview Hnonnull Hupper index other Hlt Hread.
  assert (Hsource : before = image_at_slot header prefix source.(ConcurrentFast.Record.Key')
    source.(ConcurrentFast.Record.Ptr') (dst :: suffix)).
  { subst before. rewrite /image_at_slot /image_with_records -app_assoc /=.
    by destruct source, dst. }
  assert (Hsource_key : read_key before (length prefix) = Some source.(ConcurrentFast.Record.Key')).
  { rewrite Hsource. apply read_at_slot. } (* apply uses read_at_slot for the key and pointer stored at the updated slot *)
  assert (Hoccupied : occupied_slot before (length prefix)).
  { rewrite Hsource. exists source.(ConcurrentFast.Record.Ptr').
    split; [apply read_at_slot | exact Hnonnull]. }
  rewrite length_app /= in Hlt.
  destruct (decide (index = length prefix)) as [->|Hne]. (* destruct separates the updated slot from every unchanged slot *)
  - congruence.
  - assert (Hlt' : (index < length prefix)%nat) by lia.
    eapply Z.le_trans; last exact Hupper.
    eapply (reader_view_keys_ordered _ _ Hview index (length prefix) other
      source.(ConcurrentFast.Record.Key') Hlt'); [|exact Hoccupied|exact Hread|exact Hsource_key].
    destruct (reader_view_occupied_prefix _ _ Hview) as (sentinel & _ & Hprefix). (* destruct uses reader_view_occupied_prefix for the characterization of occupied slots as those before the sentinel *)
    apply Hprefix. apply Hprefix in Hoccupied. lia.
Qed.

Local Lemma forward_shift_key_below_destination state header prefix source dst suffix : (* {a well-formed view with an occupied source and an occupied destination after it} source and destination key order {the copied source key is at most the destination key} *)
  let before := image_at_slot header (prefix ++ [source])
    dst.(ConcurrentFast.Record.Key') dst.(ConcurrentFast.Record.Ptr') suffix in
  reader_view_wf state before ->
  source.(ConcurrentFast.Record.Ptr') ≠ null ->
  dst.(ConcurrentFast.Record.Ptr') ≠ null ->
  (uint.Z source.(ConcurrentFast.Record.Key') <= uint.Z dst.(ConcurrentFast.Record.Key'))%Z.
Proof.
  intros before Hview Hsource Hdst.
  assert (Hsplit : before = image_at_slot header prefix source.(ConcurrentFast.Record.Key')
    source.(ConcurrentFast.Record.Ptr') (dst :: suffix)).
  { subst before. rewrite /image_at_slot /image_with_records -app_assoc /=.
    by destruct source, dst. }
  eapply (reader_view_keys_ordered _ _ Hview (length prefix) (length (prefix ++ [source]))).
  - rewrite length_app /=. lia.
  - rewrite Hsplit. eexists. split; [apply read_at_slot | exact Hsource]. (* eexists and apply exhibit the non-nil source pointer needed to show that its slot is occupied *)
  - eexists. split; [apply read_at_slot | exact Hdst]. (* apply uses read_at_slot for the key and pointer stored at the updated slot *)
  - rewrite Hsplit. apply read_at_slot.
  - apply read_at_slot.
Qed.

Local Definition forward_prepared_image header prefix shifted next unused new_key : reader_image := (* build the prepared slot with the requested key and its predecessor pointer as the mask *)
  image_at_slot header prefix new_key
    (fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
      (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr'))
    (shifted ++ next :: unused).

Local Definition forward_prepare_intermediate header prefix shifted sentinel next unused new_key : reader_image := (* describe the intermediate image after the first preparation write, accounting for whether the destination is nil *)
  let dst := hd sentinel shifted in
  let suffix := shifted ++ next :: unused in
  if decide (dst.(ConcurrentFast.Record.Ptr') = null)
  then image_at_slot header prefix new_key null suffix
  else forward_prepared_image header prefix shifted next unused dst.(ConcurrentFast.Record.Key').

Section ForwardPrepareProgress. (* prove reader well-formedness and progress for slot preparation and publication *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ForwardPrepareSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ForwardPrepareSemantics". (* use the named assumptions as the default for proofs in this section *)

(** the destination and predecessor come from the actual operands at one
    of the three helper call sites in [FASTInsert]. The postcondition
    records the reader view at the first store as well as at the second *)
Lemma wp_FASTInsert_prepare_progress site node_param index_param key_param addr (* {owned loop-head image, valid helper operands, and the preparation ordering bounds} generated slot preparation {returns the prepared image and forward-progress evidence for both intermediate writes, preserving the old state} *)
    old header original prefix shifted sentinel next unused index (i key written_key : w64) :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original prefix shifted sentinel next unused key i ->
  forward_prepare_bounds site header index i ->
  let before := image_with_records header (forward_loop_records prefix shifted sentinel next unused) in
  let predecessor := fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr') in
  let middle := forward_prepare_intermediate header prefix shifted sentinel next unused written_key in
  let after := forward_prepared_image header prefix shifted next unused written_key in
  forward_prepare_values site header before.(reader_records) index key =
    Some (length prefix, predecessor, written_key) ->
  (forall j other, (j < length prefix)%nat -> read_key before j = Some other ->
    (uint.Z other <= uint.Z written_key)%Z) ->
  ((hd sentinel shifted).(ConcurrentFast.Record.Ptr') ≠ null ->
    (uint.Z written_key <= uint.Z (hd sentinel shifted).(ConcurrentFast.Record.Key'))%Z) ->
  let locals := forward_prepare_locals site node_param index_param key_param addr i key in
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ locals ∗ owns_forward_image addr before }}}
    forward_prepare_expr site node_param index_param key_param
  {{{ RET #(); locals ∗ owns_forward_image addr after ∗
      ⌜(reader_view_wf old middle /\ forward_insert_progress before middle) /\
        (reader_view_wf old after /\ forward_insert_progress middle after)⌝ }}}.
Proof.
  intros Hready Hhead Hbounds before predecessor middle after Hvalues Hlower Hupper locals.
  assert (Hphase : (reader_view_wf old middle /\ forward_insert_progress before middle) /\
                   (reader_view_wf old after /\ forward_insert_progress middle after)).
  {
    pose proof (forward_prepare_slot _ _ _ _ _ _ _ _ _ _ written_key Hready Hhead) as Hprogress. (* pose proof uses forward_prepare_slot to show that both writes used to prepare the destination preserve the old reader view and advance the image *)
    subst before middle after. unfold forward_loop_records, forward_prepare_intermediate, forward_prepared_image.
    unfold forward_loop_records in Hlower.
    destruct (hd sentinel shifted). cbn zeta in Hprogress.
    exact (Hprogress Hlower Hupper).
  }
  iIntros (Φ) "(#Hatomic & Hlocals & Himage) HΦ".
  unfold before, forward_loop_records.
  iEval (unfold before, forward_loop_records) in "Himage".
  unfold before, forward_loop_records in Hvalues, Hphase.
  destruct (hd sentinel shifted) as [old_key old_ptr].
  iApply (wp_FASTInsert_prepare_store with "[$Hatomic $Hlocals $Himage]"); (* iApply uses wp_FASTInsert_prepare_store to run the generated preparation call and update the owned key and mask pointer at the destination *)
    [exact Hbounds | exact Hvalues |].
  iNext. iIntros "[Hlocals Himage]". iApply "HΦ". iFrame "Hlocals".
  iSplitL "Himage"; first iExact "Himage".
  iPureIntro. exact Hphase.
Qed.

Lemma wp_FASTInsert_publish_progress front node_param index_param ptr_param addr (* {owned masked slot with valid publication operands and fresh pointer for the new state} generated pointer publication {returns the new well-formed view and proof of forward progress} *)
    old new header prefix suffix sentinel unused (i key : w64) ptr :
  let predecessor := fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr') in
  let tail := suffix ++ sentinel :: unused in
  let before := image_at_slot header prefix key predecessor tail in
  let after := image_at_slot header prefix key ptr tail in
  reader_view_wf old before ->
  predecessor ≠ null ->
  WDFastSpec.state_wf new ->
  new.(WDFastSpec.node_capacity) = old.(WDFastSpec.node_capacity) ->
  new.(WDFastSpec.node_valid_pairs) =
    map (fun record => (record.(ConcurrentFast.Record.Key'), record.(ConcurrentFast.Record.Ptr')))
      (prefix ++ ConcurrentFast.Record.mk key ptr :: suffix) ->
  sentinel.(ConcurrentFast.Record.Ptr') = null -> ptr ≠ null ->
  ~ In null (map DurabilityFast.Record.Ptr' (map durability_record (prefix ++ suffix))) ->
  NoDup (header.(ConcurrentFast.Node.LeftmostPtr') ::
    map DurabilityFast.Record.Ptr' (map durability_record (prefix ++ suffix))) ->
  ptr ∉ (header.(ConcurrentFast.Node.LeftmostPtr') ::
    map DurabilityFast.Record.Ptr' (map durability_record (prefix ++ suffix))) ->
  (if front : bool then length prefix = O
    else sint.Z (word.add i (W64 1)) = Z.of_nat (length prefix)) ->
  (Z.of_nat (length prefix) < sint.Z header.(ConcurrentFast.Node.Records').(slice.len))%Z ->
  let locals := forward_publish_locals front node_param index_param ptr_param addr ptr i in
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ locals ∗ owns_forward_image addr before }}}
    forward_publish_expr front node_param index_param ptr_param
  {{{ RET #(); locals ∗ owns_forward_image addr after ∗
      ⌜reader_view_wf new after /\ forward_insert_progress before after⌝ }}}.
Proof.
  intros predecessor tail before after Hview Hpred Hwf Hcap Hcontents Hnil Hptr Hnonnull Hnodup
    Hfresh Hindex Hbound locals.
  pose proof (reader_view_publish_insert _ _ _ _ _ _ _ _ _ (* pose proof uses reader_view_publish_insert, which shows that replacing the mask with the new pointer publishes the binding and produces the legal next reader view *)
    Hview Hpred Hwf Hcap Hcontents Hnil Hptr Hnonnull Hnodup Hfresh) as Hprogress.
  iIntros (Φ) "(#Hatomic & Hlocals & Himage) HΦ".
  iApply (wp_FASTInsert_publish_store with "[$Hatomic $Hlocals $Himage]"); (* iApply uses wp_FASTInsert_publish_store for the generated atomic pointer publication at the selected slot *)
    [exact Hindex | exact Hbound |].
  iNext. iIntros "[Hlocals Himage]". iApply "HΦ". iFrame. done.
Qed.
End ForwardPrepareProgress.

Local Lemma forward_loop_insertion_key_below_destination state header original prefix shifted sentinel next unused key i : (* {a valid loop head whose destination holds a shifted record before a nil sentinel} insertion key bound {the insertion key is at most the current destination key} *)
  forward_loop_head state header original prefix shifted sentinel next unused key i ->
  (hd sentinel shifted).(ConcurrentFast.Record.Ptr') ≠ null ->
  sentinel.(ConcurrentFast.Record.Ptr') = null ->
  (uint.Z key <= uint.Z (hd sentinel shifted).(ConcurrentFast.Record.Key'))%Z.
Proof.
  intros [[_ [Hgreater _]] _] Hdst Hnil.
  destruct shifted as [|first shifted]; [contradiction |]. (* destruct splits shifted into its possible constructors *)
  inversion Hgreater. simpl in *. lia. (* inversion extracts the constructor facts that a matching value must satisfy *)
Qed.

Local Lemma forward_predecessor_last header prefix source : (* {a prefix ending at the source record} compute the next predecessor pointer {the result is the source's pointer} *)
  fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record (prefix ++ [source])) header.(ConcurrentFast.Node.LeftmostPtr') =
  source.(ConcurrentFast.Record.Ptr').
Proof. by rewrite map_app fold_left_app. Qed. (* rewrite reduces the predecessor calculation to the pointer of the last record in the prefix *)

Section ForwardShiftBranches. (* specialize the preparation proof to loop and front insertions *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ForwardBranchSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ForwardBranchSemantics". (* use the named assumptions as the default for proofs in this section *)

(** the actual loop call uses the predecessor key in the shift branch
    and the insert argument in the branch that found its destination *)
Lemma wp_FASTInsert_prepare_loop shift node_param index_param key_param addr (* {owned loop-head layout with the selected in-loop insertion position and valid locals} prepare the slot after the current record {both writes preserve the old reader state and forward progress} *)
    old header original prefix source shifted sentinel next unused (i key : w64) :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ->
  (if shift : bool then (uint.Z key < uint.Z source.(ConcurrentFast.Record.Key'))%Z
   else (uint.Z source.(ConcurrentFast.Record.Key') <= uint.Z key)%Z) ->
  let site := if shift then ForwardShift else ForwardInsertAfter in
  let written_key := if shift then source.(ConcurrentFast.Record.Key') else key in
  let before := image_with_records header (forward_loop_records (prefix ++ [source]) shifted sentinel next unused) in
  let middle := forward_prepare_intermediate header (prefix ++ [source]) shifted sentinel next unused written_key in
  let after := forward_prepared_image header (prefix ++ [source]) shifted next unused written_key in
  let locals := forward_prepare_locals site node_param index_param key_param addr i key in
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ locals ∗ owns_forward_image addr before }}}
    forward_prepare_expr site node_param index_param key_param
  {{{ RET #(); locals ∗ owns_forward_image addr after ∗
      ⌜(reader_view_wf old middle /\ forward_insert_progress before middle) /\
        (reader_view_wf old after /\ forward_insert_progress middle after)⌝ }}}.
Proof.
  intros Hready Hhead Hbranch site written_key before middle after locals.
  destruct (forward_loop_source _ _ _ _ _ _ _ _ _ _ _ Hready Hhead)
    as (Hsource & Hlookup & Hi & Hnext & Hlen).
  assert (Hbounds : forward_prepare_bounds site header (length prefix) i).
  { subst site. destruct shift; simpl; auto. }
  assert (Hvalue : forward_prepare_values site header before.(reader_records) (length prefix) key =
    Some (length (prefix ++ [source]),
      fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
        (map durability_record (prefix ++ [source])) header.(ConcurrentFast.Node.LeftmostPtr'),
      written_key)).
  {
    rewrite forward_predecessor_last length_app /= Nat.add_1_r.
    subst site written_key before. destruct shift; cbn [forward_prepare_values image_with_records reader_records];
      by rewrite Hlookup.
  }
  assert (Hbefore_image : before = image_at_slot header (prefix ++ [source])
    (hd sentinel shifted).(ConcurrentFast.Record.Key') (hd sentinel shifted).(ConcurrentFast.Record.Ptr')
    (shifted ++ next :: unused)).
  { subst before. unfold forward_loop_records, image_at_slot. by destruct (hd sentinel shifted). }
  pose proof (proj2 Hhead) as Hview. change (reader_view_wf old before) in Hview.
  rewrite Hbefore_image in Hview.
  assert (Hlower : forall index other, (index < length (prefix ++ [source]))%nat ->
    read_key before index = Some other -> (uint.Z other <= uint.Z written_key)%Z).
  {
    rewrite Hbefore_image.
    eapply (forward_keys_below_source old header prefix source (hd sentinel shifted)); [exact Hview | exact Hsource |]. (* eapply uses forward_keys_below_source, which shows that if the source key is at most the proposed write key, all keys through the source are at most that write key *)
    subst written_key. destruct shift; [lia |exact Hbranch].
  }
  assert (Hnil : sentinel.(ConcurrentFast.Record.Ptr') = null).
  { exact (proj1 (proj2 (proj2 (proj2 (proj2 Hready))))). }
  assert (Hupper : (hd sentinel shifted).(ConcurrentFast.Record.Ptr') ≠ null ->
    (uint.Z written_key <= uint.Z (hd sentinel shifted).(ConcurrentFast.Record.Key'))%Z).
  {
    subst written_key. destruct shift.
    - eapply (forward_shift_key_below_destination old header prefix source (hd sentinel shifted)); (* eapply uses forward_shift_key_below_destination, which shows that the source key copied during a shift is no greater than the key at an occupied destination *)
        [exact Hview | exact Hsource].
    - intros Hdst. exact (forward_loop_insertion_key_below_destination _ _ _ _ _ _ _ _ _ _ Hhead Hdst Hnil).
  }
  exact (wp_FASTInsert_prepare_progress site node_param index_param key_param addr old header original
    (prefix ++ [source]) shifted sentinel next unused (length prefix) i key written_key
    Hready Hhead Hbounds Hvalue Hlower Hupper).
Qed.

Lemma wp_FASTInsert_prepare_front node_param key_param addr (* {owned loop-head layout at the front and valid input locals} prepare the first slot {the new key is masked and both writes preserve the old reader state and forward progress} *)
    old header original sentinel next unused (i key : w64) :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original [] original sentinel next unused key i ->
  let before := image_with_records header (forward_loop_records [] original sentinel next unused) in
  let middle := forward_prepare_intermediate header [] original sentinel next unused key in
  let after := forward_prepared_image header [] original next unused key in
  let locals := forward_prepare_locals ForwardInsertFront node_param null key_param addr i key in
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ locals ∗ owns_forward_image addr before }}}
    forward_prepare_expr ForwardInsertFront node_param null key_param
  {{{ RET #(); locals ∗ owns_forward_image addr after ∗
      ⌜(reader_view_wf old middle /\ forward_insert_progress before middle) /\
        (reader_view_wf old after /\ forward_insert_progress middle after)⌝ }}}.
Proof.
  intros Hready Hhead before middle after locals.
  pose proof (proj2 Hhead) as Hview.
  pose proof Hready as (Hrep & Hroom & _ & _ & Hnil & _ & _ & _ & _ & Hslice).
  assert (Hbounds : forward_prepare_bounds ForwardInsertFront header 0 i).
  { unfold forward_prepare_bounds. rewrite Hslice. rewrite length_app /=. lia. }
  eapply wp_FASTInsert_prepare_progress; [exact Hready | exact Hhead | exact Hbounds | (* eapply uses wp_FASTInsert_prepare_progress to prepare the destination and show that forward readers can still interpret the old state *)
    reflexivity | simpl; lia |].
  intros Hdst. exact (forward_loop_insertion_key_below_destination _ _ _ _ _ _ _ _ _ _ Hhead Hdst Hnil).
Qed.
End ForwardShiftBranches.

Section ForwardInsertExit. (* prove the generated success exit after the new binding becomes visible *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations and the Go mutex package used by this section *)
        {atomic_sem : atomic.Assumptions} {sync_sem : sync.Assumptions}.
Collection ForwardExitSemantics := sem + fast_sem + atomic_sem + sync_sem. (* group the Go, FAST, atomic operation and mutex assumptions for this section *)
Local Set Default Proof Using "ForwardExitSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition forward_success_exit_code : goose_lang.expr := (* extract the generated success code that increments the count and releases the mutex *)
  ltac:(let code := eval unfold concurrent_insert_after_sentinel_code in concurrent_insert_after_sentinel_code in
    let after_for := lazymatch code with
      | context[App (App (Val (@exception_seq _ _)) (Rec BAnon BAnon ?rest))
          (App (Rec BAnon (BNamed "i") _) _)] => rest
      end in
    lazymatch after_for with
    | App (App (Val (@exception_seq _ _)) (Rec BAnon BAnon ?rest)) (If _ _ _) => exact rest
    end).

Local Definition forward_success_exit_expr (node_param : loc) : goose_lang.expr := (* substitute the node parameter location into the generated success exit *)
  (exception_do (subst "node" (#node_param)%V forward_success_exit_code))%E.

Lemma wp_FASTInsert_forward_success_exit node_param addr marker (R : WDFastSpec.State -> iProp Σ) state image : (* {the new binding is published, the count is one short, and the mutex is held} generated forward insert success exit {increments the count, returns the clean image and state resource to the mutex, and returns true} *)
  state.(WDFastSpec.node_addr) = addr ->
  image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') = marker ->
  reader_view_wf state image ->
  sint.Z (word.add image.(reader_header).(ConcurrentFast.Node.Cnt') (W64 1)) =
    Z.of_nat (length state.(WDFastSpec.node_valid_pairs)) ->
  read_right_ptr image (length state.(WDFastSpec.node_valid_pairs)) = Some null ->
  sint.Z image.(reader_header).(ConcurrentFast.Node.Records').(slice.len) =
    Z.of_nat (length image.(reader_records)) ->
  image.(reader_header).(ConcurrentFast.Node.SearchDirFlag') = W64 0 ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗
      forward_insert_mutex addr marker R ∗ own_Mutex addr.[ConcurrentFast.Node.t, "Lock"] ∗ R state ∗
      node_param ↦ addr ∗ owns_forward_image addr image }}}
    forward_success_exit_expr node_param
  {{{ RET #true; ⌜forward_insert_entry addr state (reader_add_count image) /\
                  forward_insert_progress image (reader_add_count image)⌝ }}}.
Proof.
  intros Haddr Hmarker Hview Hsize Hnil Hslice Hdir.
  iIntros (Φ) "(#Hatomic & #Hsync & #Hmutex & Hlocked & HR & Hnode & Himage) HΦ".
  rewrite /forward_success_exit_expr /forward_success_exit_code /=.
  wp_bind (forward_count_expr node_param). (* wp_bind isolates the final count update so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_forward_count _ _ _ _ Hview with "[$Hatomic $Hnode $Himage]"). (* iApply uses wp_FASTInsert_forward_count to run the generated count update while preserving reader well-formedness and forward progress *)
  iNext. iIntros "(Hnode & Himage & %Hupdate)".
  destruct Hupdate as (Hview' & Hprogress).
  assert (Hentry : forward_insert_entry addr state (reader_add_count image)).
  { exact (conj Haddr (conj Hview' (conj Hsize (conj Hnil (conj Hslice Hdir))))). }
  wp_pures. wp_auto.
  iEval (unfold forward_insert_mutex) in "Hmutex".
  wp_apply (wp_Mutex__Unlock with "[$Hsync $Hmutex $Hlocked Himage HR]") --no-auto. (* wp_apply uses wp_Mutex__Unlock for mutex release, returning the protected resources to the mutex *)
  { iExists state, (reader_add_count image). iFrame.
    iPureIntro. exact (conj Hentry Hmarker). }
  wp_pures. iApply "HΦ". done.
Qed.
End ForwardInsertExit.

Section ForwardShiftIteration. (* prove one generated record shift and its progress guarantee for readers *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ForwardIterationSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ForwardIterationSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition forward_for_code : goose_lang.expr := (* extract the generated insertion loop with its guard and index update *)
  ltac:(let code := eval unfold concurrent_insert_after_sentinel_code in concurrent_insert_after_sentinel_code in
    lazymatch code with
    | context[App (App (App (Val (@do_for _ _)) ?cond) ?body) ?post] =>
        exact (App (App (App (Val do_for) cond) body) post)
    end).

Local Definition forward_shift_code : goose_lang.expr := (* extract the branch that moves a record right *)
  ltac:(let code := eval unfold forward_for_code in forward_for_code in
    lazymatch code with
    | App (App (App _ _) (Rec BAnon BAnon (If _ ?shift _))) _ => exact shift
    end).

Local Definition forward_shift_expr (node_param index_param : loc) : goose_lang.expr := (* substitute the node and index parameter locations into the shift branch *)
  subst "node" (#node_param)%V (subst "i" (#index_param)%V forward_shift_code).

Lemma wp_FASTInsert_forward_shift node_param index_param addr (* {owned loop-head image and an active source key greater than the key being inserted} generated forward shift {moves the source right and advances the image while retaining the old abstract state} *)
    old header original prefix source shifted sentinel next unused (key i : w64) :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ->
  (uint.Z key < uint.Z source.(ConcurrentFast.Record.Key'))%Z ->
  let before := image_with_records header (forward_loop_records (prefix ++ [source]) shifted sentinel next unused) in
  let after := image_with_records header (forward_loop_records prefix (source :: shifted) sentinel next unused) in
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ node_param ↦ addr ∗ index_param ↦ i ∗
      owns_forward_image addr before }}}
    forward_shift_expr node_param index_param
  {{{ RET execute_val; node_param ↦ addr ∗ index_param ↦ i ∗ owns_forward_image addr after ∗
      ⌜forward_loop_head old header original prefix (source :: shifted) sentinel next unused key
        (word.sub i (W64 1)) /\ forward_insert_progress before after⌝ }}}.
Proof.
  intros Hready Hhead Hshift before after.
  destruct (forward_loop_source _ _ _ _ _ _ _ _ _ _ _ Hready Hhead)
    as (Hsource & Hlookup & Hi & Hnext & Hlen).
  iIntros (Φ) "(#Hatomic & Hnode & Hindex & Himage) HΦ".
  rewrite /forward_shift_expr /forward_shift_code /=.
  wp_bind (forward_prepare_expr ForwardShift node_param index_param null). (* wp_bind isolates the helper call preparing the shift destination so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_prepare_loop true node_param index_param null addr _ _ _ _ _ _ _ _ _ _ _ (* iApply uses wp_FASTInsert_prepare_loop to prepare the destination after the current record while preserving the old reader view *)
    Hready Hhead Hshift with "[$Hatomic $Hnode $Hindex $Himage]").
  iNext. iIntros "([Hnode Hindex] & Himage & %Hupdate)".
  destruct Hupdate as ((Hmiddle & Hfirst) & Hafter & Hsecond).
  assert (Hlayout : after = forward_prepared_image header (prefix ++ [source])
    shifted next unused source.(ConcurrentFast.Record.Key')).
  { subst after. rewrite /forward_prepared_image /image_at_slot /forward_loop_records
      /image_with_records forward_predecessor_last -app_assoc /=.
    by destruct source. }
  iEval (rewrite <- Hlayout) in "Himage".
  rewrite <- Hlayout in Hafter, Hsecond.
  assert (Hprogress : forward_insert_progress before after) by (* assert records progress from the current image to the next one *)
    (eapply forward_insert_progress_trans; [exact Hfirst | exact Hsecond]).
  assert (Hnew : forward_loop_head old header original prefix (source :: shifted)
    sentinel next unused key (word.sub i (W64 1))).
  {
    split; last exact Hafter.
    unfold WriteDurability.insert_loop_head.
    pose proof (proj1 Hhead) as (Hsplit & Hgreater & _ & Hrepr).
    rewrite map_app /= in Hsplit.
    split; first by rewrite Hsplit -app_assoc.
    split; first by constructor.
    split; first (rewrite length_map; word).
    rewrite <- project_forward_loop_records. exact (reader_view_represents _ _ Hafter).
  }
  wp_pures.
  wp_apply (wp_concurrent_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_concurrent_insert_fence for the modeled fence step between atomic record accesses *)
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots)".
  wp_auto.
  wp_apply (wp_concurrent_cacheline_boundary with "[//]") as (boundary) "_" --no-auto. (* wp_apply uses wp_concurrent_cacheline_boundary for the cache-line boundary test on the record index *)
  destruct boundary.
  - wp_auto. rewrite Hnext decide_True; last lia.
    wp_pures. wp_apply (wp_concurrent_flush with "[//]") --no-auto. (* wp_apply uses wp_concurrent_flush for the modeled cache-line flush on the selected record *)
    wp_pures. iApply "HΦ". rewrite /owns_forward_image. iFrame. done.
  - wp_pures. iApply "HΦ". rewrite /owns_forward_image. iFrame. done.
Qed.
End ForwardShiftIteration.

Section ForwardLegalPublish. (* prove that publishing into a prepared slot implements the abstract insert rule *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ForwardLegalSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ForwardLegalSemantics". (* use the named assumptions as the default for proofs in this section *)

(** the pointer-publication rule uses the state prescribed by the abstract insert. The durability loop lemmas fix the abstract contents
    at the in-loop and front insertion positions *)
Lemma wp_FASTInsert_publish_legal front node_param index_param ptr_param addr (* {a prepared masked slot at a legal insertion position and a legal successful insert with a fresh non-marker pointer} generated forward publication {returns a well-formed new view, forward progress, and the entry layout after the remaining count increment} *)
    old new header original prefix shifted sentinel next unused (key i : w64) (ptr : loc) :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original prefix shifted sentinel next unused key i ->
  (if front : bool then prefix = [] /\ shifted = original
   else exists earlier source, prefix = earlier ++ [source] /\
    (uint.Z source.(ConcurrentFast.Record.Key') <= uint.Z key)%Z) ->
  WDFastSpec.insert_step addr key ptr old true new ->
  ptr ≠ header.(ConcurrentFast.Node.LeftmostPtr') ->
  header.(ConcurrentFast.Node.SearchDirFlag') = W64 0 ->
  let before := forward_prepared_image header prefix shifted next unused key in
  let after := image_at_slot header prefix key ptr (shifted ++ next :: unused) in
  let locals := forward_publish_locals front node_param index_param ptr_param addr ptr i in
  reader_view_wf old before ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ locals ∗ owns_forward_image addr before }}}
    forward_publish_expr front node_param index_param ptr_param
  {{{ RET #(); locals ∗ owns_forward_image addr after ∗
      ⌜forward_insert_entry addr new (reader_add_count after) /\
        reader_view_wf new after /\ forward_insert_progress before after⌝ }}}.
Proof.
  intros Hready Hhead Hposition Hstep Hmarker_fresh Hdir before after locals Hbefore.
  pose proof (WDFastSpec.insert_step_preserves_state_wf _ _ _ _ _ _ Hstep) as Hwf.
  pose proof Hstep as Hlegal.
  apply WDFastSpec.insert_step_success_iff in Hlegal as (_ & Haddr & _ & Hptr & Hfresh & _ & Hnew_state). (* apply uses WDFastSpec.insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
  assert (Hcapacity : new.(WDFastSpec.node_capacity) = old.(WDFastSpec.node_capacity))
    by (rewrite Hnew_state; reflexivity).
  pose proof (WriteDurability.insert_ready_pairs _ _ _ _ _ _ Hready) as Hpairs. (* pose proof uses WriteDurability.insert_ready_pairs, which shows that the prepared image's original records are exactly the old state's valid pairs *)
  pose proof Hready as (_ & _ & _ & _ & _ & Hnil & Hnonnull & Hnodup & Hmarker & Hslicelen).
  pose proof (proj1 (proj1 Hhead)) as Hlayout.
  rewrite Hlayout in Hnonnull, Hnodup, Hpairs.
  assert (Hpred : fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr') ≠ null).
  {
    pose proof (forward_predecessor_in_prefix header prefix) as Hmember. (* pose proof uses forward_predecessor_in_prefix, which shows that the destination slot's predecessor pointer comes from the header marker or its prefix *)
    intros Hzero. rewrite Hzero in Hmember.
    apply elem_of_cons in Hmember as [Hsame|Hin]; first by apply Hmarker; symmetry.
    apply Hnonnull. rewrite map_app List.in_app_iff. left. by apply list_elem_of_In.
  }
  assert (Hfresh' : ptr ∉ (header.(ConcurrentFast.Node.LeftmostPtr') ::
    map DurabilityFast.Record.Ptr' (map durability_record (prefix ++ shifted)))).
  {
    intros [Hsame|Hin]%elem_of_cons; first congruence.
    apply Hfresh.
    rewrite Hpairs map_map.
    rewrite map_app in Hin.
    apply list_elem_of_In in Hin. exact Hin.
  }
  assert (Hcontents : new.(WDFastSpec.node_valid_pairs) =
    map (fun record => (record.(ConcurrentFast.Record.Key'), record.(ConcurrentFast.Record.Ptr')))
      (prefix ++ ConcurrentFast.Record.mk key ptr :: shifted)).
  {
    destruct front.
    - destruct Hposition as [-> ->].
      rewrite (WriteDurability.insert_front_pairs _ _ _ _ _ _ _ _ _ _ _ Hready (proj1 Hhead) Hstep).
      simpl. rewrite map_map. reflexivity.
    - destruct Hposition as (earlier & source & -> & Hle).
      pose proof (proj1 Hhead) as Hproject.
      rewrite map_app /= in Hproject.
      rewrite (WriteDurability.insert_loop_publish_pairs _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hready
        Hproject Hle Hstep).
      rewrite !map_app /= !map_map. reflexivity.
  }
  assert (Hsite : if front then length prefix = O
      else sint.Z (word.add i (W64 1)) = Z.of_nat (length prefix)).
  {
    destruct front.
    - by destruct Hposition as [-> _].
    - destruct Hposition as (earlier & source & -> & Hle).
      destruct (forward_loop_source _ _ _ _ _ _ _ _ _ _ _ Hready Hhead) as (_ & _ & _ & Hnext & _). (* destruct uses forward_loop_source to derive the pointer facts for the active source record and its shifted neighbor from the loop invariant *)
      by rewrite length_app /= Nat.add_1_r.
  }
  assert (Hbound : (Z.of_nat (length prefix) < sint.Z header.(ConcurrentFast.Node.Records').(slice.len))%Z).
  {
    pose proof (WriteDurability.insert_loop_ready_bounds _ _ _ _ _ _ _ _ _ _ (* pose proof uses WriteDurability.insert_loop_ready_bounds to derive the loop index and destination bounds from the prepared layout and loop invariant *)
      Hready (proj1 Hhead)) as (_ & _ & Hlen).
    by rewrite length_map in Hlen.
  }
  iIntros (Φ) "(#Hatomic & Hlocals & Himage) HΦ".
  iApply (wp_FASTInsert_publish_progress front node_param index_param ptr_param addr (* iApply uses wp_FASTInsert_publish_progress to write the new pointer and show forward progress into the new reader state *)
    old new header prefix shifted next unused i key ptr Hbefore Hpred Hwf Hcapacity Hcontents
    Hnil Hptr ltac:(by rewrite map_app) ltac:(by rewrite map_app) Hfresh' Hsite Hbound
    with "[$Hatomic $Hlocals $Himage]").
  iNext. iIntros "(Hlocals & Himage & %Hupdate)".
  destruct Hupdate as (Hafter & Hprogress).
  pose proof (reader_view_represents _ _ Hafter) as Hrep.
  unfold reader_image_represents in Hrep. subst after.
  cbn [image_at_slot image_with_records reader_header reader_records] in Hrep.
  rewrite map_app /= map_app in Hrep.
  assert (Hpair_map : new.(WDFastSpec.node_valid_pairs) =
    map WriteDurability.record_pair (map durability_record prefix ++
      DurabilityFast.Record.mk key ptr :: map durability_record shifted)).
  { rewrite Hcontents !map_app /= !map_map. reflexivity. }
  destruct (WriteDurability.insert_published_from_layout _ _ _ _ _ _ _ _ _ _ _
    Hready Hlayout Hpair_map Hrep) as (_ & Hcount & (first_nil & Hlookup & Hfirst_nil) & _ & Hslice).
  iApply "HΦ". iFrame.
  iPureIntro. split; last by split.
  unfold forward_insert_entry.
  split; first (rewrite Hnew_state; exact (eq_sym Haddr)).
  split; first exact (proj1 (reader_view_count_store _ _ Hafter)).
  split; first exact Hcount.
  split.
  - change (option_map ConcurrentFast.Record.Ptr'
      (nth_error (prefix ++ ConcurrentFast.Record.mk key ptr :: shifted ++ next :: unused)
        (length new.(WDFastSpec.node_valid_pairs))) = Some null).
    assert (Hmap : map durability_record (prefix ++ ConcurrentFast.Record.mk key ptr :: shifted ++ next :: unused) =
      map durability_record prefix ++ DurabilityFast.Record.mk key ptr ::
        map durability_record shifted ++ durability_record next :: map durability_record unused).
    { by rewrite map_app /= map_app. }
    rewrite <- Hmap in Hlookup. rewrite nth_error_map in Hlookup.
    destruct (nth_error (prefix ++ ConcurrentFast.Record.mk key ptr :: shifted ++ next :: unused) (* destruct separates the record returned by lookup from the missing-index case *)
      (length new.(WDFastSpec.node_valid_pairs))) as [record|]; last discriminate.
    injection Hlookup as <-. exact (f_equal Some Hfirst_nil). (* injection derives equality of the arguments to the matching constructors *)
  - split; last exact Hdir.
    cbn [reader_add_count image_at_slot image_with_records reader_header reader_records durability_header
      ConcurrentFast.Node.Records' DurabilityFast.Node.Records'] in Hslice |- *.
    rewrite Hslice !length_app /= !length_app /= !length_map. reflexivity.
Qed.
End ForwardLegalPublish.

Section ForwardInsertLoop. (* prove repeated shifts in the generated loop *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ForwardLoopSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ForwardLoopSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition forward_found_code : goose_lang.expr := (* extract the loop branch that runs when it finds the insertion position *)
  ltac:(let code := eval unfold forward_for_code in forward_for_code in
    lazymatch code with
    | App (App (App _ _) (Rec BAnon BAnon (If _ _ ?found))) _ => exact found
    end).

Local Definition forward_loop_locals node_param key_param ptr_param inserted_param index_param (* describe ownership of the loop parameters, index, and false inserted flag *)
    (addr : loc) (key : w64) (ptr : loc) (i : w64) : iProp Σ :=
  (node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗ inserted_param ↦ false ∗ index_param ↦ i)%I.

Local Definition forward_subst_loop (node_param key_param ptr_param inserted_param index_param : loc) (* replace loop variable names with their actual parameter locations *)
    (code : goose_lang.expr) : goose_lang.expr :=
  subst "node" (#node_param)%V (subst "key" (#key_param)%V (subst "ptr" (#ptr_param)%V
  (subst "inserted" (#inserted_param)%V (subst "i" (#index_param)%V code)))).

Definition forward_found_expr node_param key_param ptr_param inserted_param index_param : goose_lang.expr := (* instantiate the found-position branch with the current local variable locations *)
  forward_subst_loop node_param key_param ptr_param inserted_param index_param forward_found_code.

Local Definition forward_for_expr node_param key_param ptr_param inserted_param index_param : goose_lang.expr := (* instantiate the generated insertion loop with the current local variable locations *)
  forward_subst_loop node_param key_param ptr_param inserted_param index_param forward_for_code.

(** each continuing iteration advances forward progress. At the first
    non-shift branch, the loop invariant supplies the layout required by the publication contract *)
Lemma wp_FASTInsert_forward_loop node_param key_param ptr_param inserted_param index_param addr (* {owned prepared loop image and a contract for the found-position branch} generated forward insert loop {returns the found-branch postcondition or the front-insert layout, with shift progress accounted for} *)
    old header original sentinel next unused (key : w64) (ptr : loc)
    start prefix shifted (i : w64) (Q : iProp Σ) :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original prefix shifted sentinel next unused key i ->
  forward_insert_progress start (image_with_records header (forward_loop_records prefix shifted sentinel next unused)) ->
  is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗
  forward_loop_locals node_param key_param ptr_param inserted_param index_param addr key ptr i ∗
  owns_forward_image addr (image_with_records header (forward_loop_records prefix shifted sentinel next unused)) -∗
  □ (∀ i prefix source shifted,
    let before := image_with_records header (forward_loop_records (prefix ++ [source]) shifted sentinel next unused) in
    ⌜forward_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ∧
       (uint.Z source.(ConcurrentFast.Record.Key') <= uint.Z key)%Z ∧ forward_insert_progress start before⌝ -∗
    forward_loop_locals node_param key_param ptr_param inserted_param index_param addr key ptr i -∗
    owns_forward_image addr before -∗
    WP forward_found_expr node_param key_param ptr_param inserted_param index_param
      {{ result, ⌜result = break_val⌝ ∗ Q }}) -∗
  WP forward_for_expr node_param key_param ptr_param inserted_param index_param
    {{ result, ⌜result = execute_val⌝ ∗
      ((∃ i,
        let after := image_with_records header (forward_loop_records [] original sentinel next unused) in
        ⌜forward_loop_head old header original [] original sentinel next unused key i ∧
          forward_insert_progress start after⌝ ∗
        forward_loop_locals node_param key_param ptr_param inserted_param index_param addr key ptr i ∗
        owns_forward_image addr after) ∨ Q) }}.
Proof.
  intros Hready Hhead Hprogress.
  iIntros "(#Hatomic & (Hnode & Hkey & Hptr & Hinserted & Hindex) & Himage) #Hfound".
  iAssert (∃ (i : w64) prefix shifted, (* iAssert records loop locals, layout, and forward progress from the initial image *)
      "%Hhead" ∷ ⌜forward_loop_head old header original prefix shifted sentinel next unused key i⌝ ∗
      "%Hprogress" ∷ ⌜forward_insert_progress start
        (image_with_records header (forward_loop_records prefix shifted sentinel next unused))⌝ ∗
      "Hnode" ∷ node_param ↦ addr ∗ "Hkey" ∷ key_param ↦ key ∗ "Hptr" ∷ ptr_param ↦ ptr ∗
      "Hinserted" ∷ inserted_param ↦ false ∗ "Hindex" ∷ index_param ↦ i ∗
      "Himage" ∷ owns_forward_image addr (image_with_records header
        (forward_loop_records prefix shifted sentinel next unused)))%I with
      "[Hnode Hkey Hptr Hinserted Hindex Himage]" as "HI".
  { iExists i, prefix, shifted. rewrite /named. iFrame. done. }
  clear Hhead Hprogress.
  rewrite /forward_for_expr /forward_subst_loop /forward_for_code /=.
  wp_pures. wp_for "HI". (* wp_for uses the loop rule, establishing the body from the supplied loop invariant *)
  assert (Hzero : sint.Z (W64 0) = 0%Z) by reflexivity.
  rewrite Hzero.
  wp_if_destruct. (* wp_if_destruct verifies the two generated conditional branches under their respective tests *)
  - destruct prefix0 as [|source unshifted] using rev_ind.
    { destruct Hhead as [[_ [_ [Hi _]]] _]. simpl in Hi. exfalso. lia. }
    destruct (forward_loop_source _ _ _ _ _ _ _ _ _ _ _ Hready Hhead)
      as (Hsource & Hlookup & Hi & Hnext & Hlen).
    iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots)".
    iEval (unfold owns_forward_slots; cbn [image_with_records reader_records reader_header]) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([Hsource_key Hsource_ptr] & Hput)". (* iDestruct uses big_sepL_lookup_acc for access to one record in the separating conjunction, with a way to rebuild it *)
    wp_auto. rewrite Hi decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[$Hsource_key $Hsource_ptr]") as "Hslots".
    iAssert (owns_forward_image addr (image_with_records header (* iAssert packages ownership of the individual header and record fields into the image resource *)
      (forward_loop_records (unshifted ++ [source]) shifted0 sentinel next unused))) with
      "[Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots]" as "Himage".
    { rewrite /owns_forward_image /=. iFrame. }
    case_bool_decide as Hgreater. (* case_bool_decide splits the Boolean test and introduces its corresponding fact in each branch *)
    + wp_pures.
      iApply (wp_FASTInsert_forward_shift with "[$Hatomic $Hnode $Hindex $Himage]"); (* iApply uses wp_FASTInsert_forward_shift to run one shift and show that the resulting reader image advances while representing the old state *)
        [exact Hready | exact Hhead | exact Hgreater |].
      iNext. iIntros "(Hnode & Hindex & Himage & %Hupdate)".
      destruct Hupdate as (Hnew & Hstep).
      wp_for_post. (* wp_for_post uses the loop-post rule, returning to the next iteration with the reestablished invariant *)
      iExists (word.sub i0 (W64 1)), unshifted, (source :: shifted0).
      rewrite /named. iFrame.
      iPureIntro. split; first exact Hnew.
      eapply forward_insert_progress_trans; eauto. (* eapply uses forward_insert_progress_trans for transitivity of forward progress across successive images *)
    + wp_pures.
      iPoseProof ("Hfound" $! i0 unshifted source shifted0 with
        "[] [Hnode Hkey Hptr Hinserted Hindex] Himage") as "Hbranch".
      { iPureIntro. split; first exact Hhead. split; [lia | exact Hprogress]. }
      { rewrite /forward_loop_locals. iFrame. }
      iApply (wp_wand with "Hbranch"). (* iApply with wp_wand connects publication in the selected branch to the loop exit rule *)
      iIntros (result) "(-> & HQ)".
      iApply wp_for_post_break. iSplit; first done. by iRight. (* iApply uses wp_for_post_break for the loop-exit rule, transferring the break result to the continuation *)
  - assert (Hempty : prefix0 = []).
    { destruct Hhead as [[_ [_ [Hi _]]] _]. destruct prefix0; [reflexivity | simpl in Hi; exfalso; lia]. }
    subst prefix0.
    assert (Horiginal : original = shifted0).
    { apply durability_records_inj. exact (proj1 (proj1 Hhead)). } (* apply uses durability_records_inj, which shows that if converted record lists agree, the original concurrent record lists agree *)
    subst shifted0.
    iSplit; first done. iLeft. iExists i0. rewrite /forward_loop_locals. iFrame. done.
Qed.
End ForwardInsertLoop.

Section ForwardPublishBranches. (* prove the two branches that publish the new binding *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ForwardPublishBranchesSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ForwardPublishBranchesSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition forward_front_code : goose_lang.expr := (* extract the generated front-insert branch that runs when the loop did not insert *)
  ltac:(let code := eval unfold concurrent_insert_after_sentinel_code in concurrent_insert_after_sentinel_code in
    match code with
    | context[(if: ?cond then ?body else _)%E] =>
      lazymatch cond with context[Var "inserted"] => exact body end
    end).

Local Definition forward_front_expr node_param key_param ptr_param : goose_lang.expr := (* instantiate the front-insert branch with the input parameter locations *)
  forward_subst_loop node_param key_param ptr_param null null forward_front_code.

Local Definition forward_post_publish addr node_param (state : WDFastSpec.State) (* describe an image of the published state whose count still needs its final increment *)
    (start : reader_image) : iProp Σ :=
  ∃ image, node_param ↦ addr ∗ owns_forward_image addr image ∗
    ⌜reader_view_wf state image /\ forward_insert_entry addr state (reader_add_count image) /\
      forward_insert_progress start image⌝.

Lemma wp_FASTInsert_forward_found node_param key_param ptr_param inserted_param index_param addr (* {owned loop-head image at a found position and a legal successful insert} generated found-position branch {publishes the new pair and establishes the new view with progress from the starting image} *)
    old new header original prefix source shifted sentinel next unused start (key i : w64) ptr :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ->
  (uint.Z source.(ConcurrentFast.Record.Key') <= uint.Z key)%Z ->
  forward_insert_progress start
    (image_with_records header (forward_loop_records (prefix ++ [source]) shifted sentinel next unused)) ->
  WDFastSpec.insert_step addr key ptr old true new ->
  ptr ≠ header.(ConcurrentFast.Node.LeftmostPtr') ->
  header.(ConcurrentFast.Node.SearchDirFlag') = W64 0 ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗
      forward_loop_locals node_param key_param ptr_param inserted_param index_param addr key ptr i ∗
      owns_forward_image addr (image_with_records header
        (forward_loop_records (prefix ++ [source]) shifted sentinel next unused)) }}}
    forward_found_expr node_param key_param ptr_param inserted_param index_param
  {{{ RET break_val; inserted_param ↦ true ∗ forward_post_publish addr node_param new start }}}.
Proof.
  intros Hready Hhead Hbranch Hstart Hlegal Hfresh Hdir.
  destruct (forward_loop_source _ _ _ _ _ _ _ _ _ _ _ Hready Hhead)
    as (_ & _ & _ & Hnext & Hlen).
  iIntros (Φ) "(#Hatomic & (Hnode & Hkey & Hptr & Hinserted & Hindex) & Himage) HΦ".
  rewrite /forward_found_expr /forward_subst_loop /forward_found_code /=.
  wp_bind (forward_prepare_expr ForwardInsertAfter node_param index_param key_param). (* wp_bind isolates the helper call preparing the slot after the current record so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_prepare_loop false node_param index_param key_param addr _ _ _ _ _ _ _ _ _ _ _ (* iApply uses wp_FASTInsert_prepare_loop to prepare the destination after the current record while preserving the old reader view *)
    Hready Hhead Hbranch with "[$Hatomic $Hnode $Hindex $Hkey $Himage]").
  iNext. iIntros "((Hnode & Hindex & Hkey) & Himage & %Hupdate)".
  destruct Hupdate as ((_ & Hfirst) & Hprepared & Hsecond).
  wp_pures. wp_apply (wp_concurrent_insert_fence with "[//]") --no-auto. wp_pures. (* wp_apply uses wp_concurrent_insert_fence for the modeled fence step between atomic record accesses *)
  wp_bind (forward_publish_expr false node_param index_param ptr_param). (* wp_bind isolates the publication store inside the insertion loop so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_publish_legal false node_param index_param ptr_param addr old new header original (* iApply uses wp_FASTInsert_publish_legal to publish the new pointer at the front or after a record and establish the legal next reader image *)
    (prefix ++ [source]) shifted sentinel next unused key i ptr Hready Hhead ltac:(exists prefix, source; split; [reflexivity | exact Hbranch]) Hlegal Hfresh Hdir Hprepared
    with "[$Hatomic $Hnode $Hindex $Hptr $Himage]").
  iNext. iIntros "((Hnode & Hptr & Hindex) & Himage & %Hfinal_store)".
  destruct Hfinal_store as (Hentry & Hview & Hpublish).
  wp_pures.
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots)".
  wp_auto. rewrite Hnext decide_True; last lia.
  wp_pures. wp_apply (wp_concurrent_flush with "[//]") --no-auto. (* wp_apply uses wp_concurrent_flush for the modeled cache-line flush on the selected record *)
  wp_auto. iApply "HΦ". iFrame "Hinserted".
  iExists (image_at_slot header (prefix ++ [source]) key ptr (shifted ++ next :: unused)).
  iFrame "Hnode". iSplitL "Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots".
  { rewrite /owns_forward_image /=. iFrame. }
  iPureIntro. split; first exact Hview. split; first exact Hentry.
  eapply forward_insert_progress_trans; first exact Hstart. (* eapply uses forward_insert_progress_trans for transitivity of forward progress across successive images *)
  eapply forward_insert_progress_trans; first exact Hfirst.
  eapply forward_insert_progress_trans; [exact Hsecond | exact Hpublish].
Qed.

Lemma wp_FASTInsert_forward_front node_param key_param ptr_param addr (* {owned loop-head image at the front and a legal successful insert} generated front-insert branch {publishes the first pair and establishes the new view with progress from the starting image} *)
    old new header original sentinel next unused start (key i : w64) ptr :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original [] original sentinel next unused key i ->
  forward_insert_progress start
    (image_with_records header (forward_loop_records [] original sentinel next unused)) ->
  WDFastSpec.insert_step addr key ptr old true new ->
  ptr ≠ header.(ConcurrentFast.Node.LeftmostPtr') ->
  header.(ConcurrentFast.Node.SearchDirFlag') = W64 0 ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗
      owns_forward_image addr (image_with_records header (forward_loop_records [] original sentinel next unused)) }}}
    forward_front_expr node_param key_param ptr_param
  {{{ RET execute_val; forward_post_publish addr node_param new start }}}.
Proof.
  intros Hready Hhead Hstart Hlegal Hfresh Hdir.
  pose proof Hready as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hslice).
  assert (Hlen : (0 < sint.Z header.(ConcurrentFast.Node.Records').(slice.len))%Z).
  { rewrite Hslice length_app /=. lia. }
  iIntros (Φ) "(#Hatomic & Hnode & Hkey & Hptr & Himage) HΦ".
  rewrite /forward_front_expr /forward_subst_loop /forward_front_code /=.
  wp_bind (forward_prepare_expr ForwardInsertFront node_param null key_param). (* wp_bind isolates the helper call preparing the front slot so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_prepare_front node_param key_param addr _ _ _ _ _ _ i key Hready Hhead (* iApply uses wp_FASTInsert_prepare_front to prepare the first slot with the new key under the marker's mask while preserving the old reader view *)
    with "[$Hatomic $Hnode $Hkey $Himage]").
  iNext. iIntros "((Hnode & Hkey) & Himage & %Hupdate)".
  destruct Hupdate as ((_ & Hfirst) & Hprepared & Hsecond).
  wp_pures. wp_apply (wp_concurrent_insert_fence with "[//]") --no-auto. wp_pures. (* wp_apply uses wp_concurrent_insert_fence for the modeled fence step between atomic record accesses *)
  wp_bind (forward_publish_expr true node_param null ptr_param). (* wp_bind isolates the publication store at the front so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_publish_legal true node_param null ptr_param addr old new header original (* iApply uses wp_FASTInsert_publish_legal to publish the new pointer at the front or after a record and establish the legal next reader image *)
    [] original sentinel next unused key i ptr Hready Hhead ltac:(by split) Hlegal Hfresh Hdir Hprepared
    with "[$Hatomic $Hnode $Hptr $Himage]").
  iNext. iIntros "((Hnode & Hptr & _) & Himage & %Hfinal_store)".
  destruct Hfinal_store as (Hentry & Hview & Hpublish).
  wp_pures.
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots)".
  wp_auto.
  assert (Hzero : sint.Z (W64 0) = 0%Z) by reflexivity.
  rewrite Hzero decide_True; last lia.
  wp_pures. wp_apply (wp_concurrent_flush with "[//]") --no-auto. (* wp_apply uses wp_concurrent_flush for the modeled cache-line flush on the selected record *)
  wp_pures. iApply "HΦ".
  iExists (image_at_slot header [] key ptr (original ++ next :: unused)).
  iFrame "Hnode". iSplitL "Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots".
  { rewrite /owns_forward_image /=. iFrame. }
  iPureIntro. split; first exact Hview. split; first exact Hentry.
  eapply forward_insert_progress_trans; first exact Hstart. (* eapply uses forward_insert_progress_trans for transitivity of forward progress across successive images *)
  eapply forward_insert_progress_trans; first exact Hfirst.
  eapply forward_insert_progress_trans; [exact Hsecond | exact Hpublish].
Qed.
End ForwardPublishBranches.

Section ForwardInsertRemainder. (* combine the loop, publication branches, and common success exit *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations and the Go mutex package used by this section *)
        {atomic_sem : atomic.Assumptions} {sync_sem : sync.Assumptions}.
Collection ForwardRemainderSemantics := sem + fast_sem + atomic_sem + sync_sem. (* group the Go, FAST, atomic operation and mutex assumptions for this section *)
Local Set Default Proof Using "ForwardRemainderSemantics". (* use the named assumptions as the default for proofs in this section *)

Lemma wp_FASTInsert_forward_remainder node_param key_param ptr_param addr marker (* {held mutex, a prepared forward-entry image, and a legal successful insert} generated successful insert remainder {publishes the new pair, returns true, and restores the mutex with a clean image that advances the starting image} *)
    (R : WDFastSpec.State -> iProp Σ) old new image (key : w64) ptr :
  forward_insert_entry addr old image ->
  image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') = marker ->
  (length old.(WDFastSpec.node_valid_pairs) < old.(WDFastSpec.node_capacity))%nat ->
  WDFastSpec.insert_step addr key ptr old true new ->
  ptr ≠ image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗
      forward_insert_mutex addr marker R ∗ own_Mutex addr.[ConcurrentFast.Node.t, "Lock"] ∗ R new ∗
      node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗ owns_forward_image addr image }}}
    concurrent_insert_after_sentinel node_param key_param ptr_param
  {{{ RET #true; ⌜exists after, forward_insert_entry addr new after /\
      forward_insert_progress image after⌝ }}}.
Proof.
  destruct image as [header records].
  intros Hentry Hmarker Hroom Hstep Hfresh.
  destruct (forward_entry_loop_ready addr old header records Hentry Hroom)
    as (original & sentinel & next & unused & -> & Hready).
  set (start := image_with_records header (original ++ sentinel :: next :: unused)).
  set (i := word.sub header.(ConcurrentFast.Node.Cnt') (W64 1)).
  pose proof Hentry as (_ & Hview & _ & _ & _ & Hdir).
  assert (Hhead : forward_loop_head old header original original [] sentinel next unused key i).
  {
    split.
    - apply (WriteDurability.insert_loop_ready_at_start _ _ _ _ _ _ _ Hready). (* apply uses WriteDurability.insert_loop_ready_at_start, which shows that the loop invariant holds when scanning starts at the last original record *)
    - exact Hview.
  }
  iIntros (Φ) "(#Hatomic & #Hsync & #Hmutex & Hlocked & HR & Hnode & Hkey & Hptr & Himage) HΦ".
  rewrite /concurrent_insert_after_sentinel /concurrent_insert_after_sentinel_code /=.
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots)".
  wp_pures. wp_alloc inserted_param as "Hinserted".
  wp_pures. wp_store.
  wp_pures. wp_alloc index_param as "Hindex".
  wp_pures. wp_load. wp_pures. wp_load. wp_pures. wp_store.
  iAssert (owns_forward_image addr start) with (* iAssert packages ownership of the individual header and record fields into the image resource *)
    "[Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots]" as "Himage".
  { rewrite /owns_forward_image /start /=. iFrame. }
  do 4 wp_pure.
  wp_bind (forward_for_expr node_param key_param ptr_param inserted_param index_param). (* wp_bind isolates the generated insertion loop so the surrounding code can be handled afterward *)
  iApply (wp_wand with "[Hnode Hkey Hptr Himage Hinserted Hindex]"). (* iApply with wp_wand connects the established WP to the postcondition expected by the surrounding code *)
  {
    iApply (wp_FASTInsert_forward_loop node_param key_param ptr_param inserted_param index_param (* iApply uses wp_FASTInsert_forward_loop to run the generated loop until the position is found or the scan reaches the front, composing progress across shifts *)
      addr old header original sentinel next unused key ptr start original [] i
      (inserted_param ↦ true ∗ forward_post_publish addr node_param new start)%I
      Hready Hhead (forward_insert_progress_refl start)
      with "[$Hatomic $Himage Hnode Hkey Hptr Hinserted Hindex]").
    { rewrite /forward_loop_locals /i. iFrame. }
    iModIntro. iIntros (index prefix source shifted) "%Hcase Hlocals Himage".
    destruct Hcase as (Hloop & Hbranch & Hprogress).
    iApply (wp_FASTInsert_forward_found node_param key_param ptr_param inserted_param index_param (* iApply uses wp_FASTInsert_forward_found to publish after the record found by the loop and establish progress from the starting image *)
      addr old new header original prefix source shifted sentinel next unused start key index ptr
      Hready Hloop Hbranch Hprogress Hstep Hfresh Hdir with "[$Hatomic $Hlocals $Himage]").
    iNext. iIntros "$". done.
  }
  iIntros (result) "(-> & Hexit)". wp_pures.
  wp_bind (if: _ then _ else _)%E. (* wp_bind isolates the next conditional, keeping its continuation separate so the surrounding code can be handled afterward *)
  set (after_front := (λ result : goose_lang.val, ⌜result = execute_val⌝ ∗
    forward_post_publish addr node_param new start)%I).
  iApply (wp_wand _ _ _ after_front with "[Hexit]"). (* iApply with wp_wand gives the optional front-insert branch the postcondition required by the common exit *)
  - iDestruct "Hexit" as "[(%index & %Hcase & Hlocals & Himage) | [Hinserted Hpublished]]".
    + destruct Hcase as (Hloop & Hprogress).
      iDestruct "Hlocals" as "(Hnode & Hkey & Hptr & Hinserted & Hindex)".
      wp_pures. wp_load. wp_pures.
      iApply (wp_FASTInsert_forward_front node_param key_param ptr_param addr old new header original sentinel (* iApply uses wp_FASTInsert_forward_front to publish at the front and establish progress from the starting image *)
        next unused start key index ptr Hready Hloop Hprogress Hstep Hfresh Hdir
        with "[$Hatomic $Hnode $Hkey $Hptr $Himage]").
      iNext. iIntros "$". done.
    + wp_pures. wp_load. wp_pures. subst after_front. by iFrame.
  - iIntros (result) "(-> & %published & Hnode & Himage & %Hpublished)".
    destruct Hpublished as (Hview' & Hentry' & Hprogress).
    do 3 wp_pure.
    destruct Hentry' as (Haddr & _ & Hcount & Hnil & Hslice & Hdir').
    pose proof (forward_leftmost_fixed _ _ Hprogress) as Hleft.
    change (Some header.(ConcurrentFast.Node.LeftmostPtr') =
      Some published.(reader_header).(ConcurrentFast.Node.LeftmostPtr')) in Hleft.
    injection Hleft as Hsame_marker. (* injection derives equality of the arguments to the matching constructors *)
    change (header.(ConcurrentFast.Node.LeftmostPtr') = marker) in Hmarker.
    assert (Hpublished_marker : published.(reader_header).(ConcurrentFast.Node.LeftmostPtr') = marker) by congruence.
    iApply (wp_FASTInsert_forward_success_exit node_param addr marker R new published Haddr (* iApply uses wp_FASTInsert_forward_success_exit, which shows that finalize the count, restore the mutex's clean image and state resource, and return true *)
      Hpublished_marker Hview' Hcount Hnil Hslice Hdir'
      with "[$Hatomic $Hsync $Hmutex $Hlocked $HR $Hnode $Himage]").
    iNext. iIntros "%Hupdate". destruct Hupdate as (Hfinal & Hcount_step).
    iApply "HΦ". iPureIntro.
    exists (reader_add_count published). split; first exact Hfinal.
    eapply forward_insert_progress_trans; eauto. (* eapply uses forward_insert_progress_trans for transitivity of forward progress across successive images *)
Qed.
End ForwardInsertRemainder.


From iris.base_logic.lib Require Import ghost_var. (* use proof-only variables whose ownership can be shared *)

Section ForwardInsert. (* prove the whole insert call using the mutex and caller's state token *)
Context `{hG : heapGS Σ, !ffi_semantics _ _, !ghost_varG Σ WDFastSpec.State}. (* assume a Goose heap model, external call semantics, and proof-only variables for the abstract state *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations and the Go mutex package used by this section *)
        {atomic_sem : atomic.Assumptions} {sync_sem : sync.Assumptions}.
Collection ActualForwardInsertSemantics := sem + fast_sem + atomic_sem + sync_sem. (* group the Go, FAST, atomic operation and mutex assumptions for this section *)
Local Set Default Proof Using "ActualForwardInsertSemantics". (* use the named assumptions as the default for proofs in this section *)

Definition forward_state_mutex addr γ marker : iProp Σ := (* put half of the abstract state token under the forward insert mutex *)
  forward_insert_mutex addr marker (fun state => ghost_var γ (1/2) state).

Lemma init_forward_state_mutex E addr old image : (* {owned forward-entry image and an uninitialized mutex cell} initialize the forward state mutex {the mutex holds the image and one state share, and the caller receives the other share} *)
  forward_insert_entry addr old image ->
  let marker := image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') in
  addr.[ConcurrentFast.Node.t, "Lock"] ↦ (zero_val sync.Mutex.t) -∗
  owns_forward_image addr image ={E}=∗
  ∃ γ, forward_state_mutex addr γ marker ∗ ghost_var γ (1/2) old.
Proof.
  intros Hentry marker.
  iIntros "Hlock Himage".
  iMod (ghost_var_alloc old) as (γ) "[Hcaller Hprotected]". (* iMod allocates the initial abstract state token and provides its two shares *)
  iMod (init_Mutex (forward_insert_mutex_body addr marker (fun state => ghost_var γ (1/2) state)) (* iMod initializes the Go mutex with the resources it will protect *)
    with "Hlock [Himage Hprotected]") as "#Hmutex".
  { iNext. iExists old, image. iFrame. done. }
  iModIntro. iExists γ. rewrite /forward_state_mutex /forward_insert_mutex. iFrame "#∗".
Qed.

(** at lock acquisition the two ghost shares identify the actual
    starting abstract state. Only the successful branch changes it *)
Lemma wp_FASTInsert_forward addr γ marker old (key : w64) (ptr : loc) : (* {fresh inputs, initialized packages, the forward state mutex, and the caller's starting-state share} FASTInsert {returns a legal result and the caller's resulting-state share, with entry images related by forward progress} *)
  WriteDurability.insert_input_fresh old marker key ptr ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗
      forward_state_mutex addr γ marker ∗ ghost_var γ (1/2) old }}}
    @! ConcurrentFast.FASTInsert #addr #key #ptr
  {{{ (ok : bool) new before after, RET #ok; ghost_var γ (1/2) new ∗
      ⌜WDFastSpec.insert_step addr key ptr old ok new ∧
        forward_insert_entry addr old before ∧ forward_insert_entry addr new after ∧
        forward_insert_progress before after⌝ }}}.
Proof.
  intros (Hkey & Hptr & Hfresh & Hmarker_fresh).
  iIntros (Φ) "(#Hatomic & #Hsync & #Hmutex & Hcaller) HΦ".
  iApply (wp_FASTInsert_forward_entry addr marker (fun state => ghost_var γ (1/2) state) (* iApply uses wp_FASTInsert_forward_entry, which shows that acquire the mutex and check capacity, then return false if full or prepare the next sentinel and continue *)
    (ghost_var γ (1/2) old) key ptr Φ with "[$Hatomic $Hsync $Hmutex] Hcaller").
  iSplit.
  - iIntros (state image) "%Hfull Hcaller Hprotected".
    iDestruct (ghost_var_agree with "Hcaller Hprotected") as %Hagree. subst state. (* iDestruct uses ghost_var_agree for agreement of two shares of the same proof-only variable *)
    destruct Hfull as (Hentry & Hcapacity).
    pose proof Hentry as (Haddr & Hview & _).
    pose proof (reader_view_represents _ _ Hview) as (Hwf & _).
    assert (Hstep : WDFastSpec.insert_step addr key ptr old false old). (* assert states the abstract insert step used to relate the concrete update to the logical result *)
    { apply WDFastSpec.insert_step_full_iff. intuition congruence. } (* apply uses WDFastSpec.insert_step_full_iff for the full-node rule, which identifies the unchanged abstract state *)
    iFrame "Hprotected". iNext. iApply ("HΦ" $! false old image image). iFrame "Hcaller".
    iPureIntro. intuition auto using forward_insert_progress_refl.
  - iIntros (node_param key_param ptr_param state image) "%Hstate Hlocked Hcaller Hprotected
      (Hnode & Hkey & Hptr & Himage)".
    iDestruct (ghost_var_agree with "Hcaller Hprotected") as %Hagree. subst state.
    destruct Hstate as (Hentry & Hmarker & Hroom).
    pose proof Hentry as (Haddr & Hview & _).
    pose proof (reader_view_represents _ _ Hview) as (Hwf & _).
    set (new := WDFastSpec.node_state_with_valid_pair_values old
      (WDFastSpec.insert_spec old.(WDFastSpec.node_valid_pairs) key ptr)).
    assert (Hstep : WDFastSpec.insert_step addr key ptr old true new).
    { apply WDFastSpec.insert_step_success_iff. intuition congruence. } (* apply uses WDFastSpec.insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
    assert (Hfresh_marker : ptr ≠ image.(reader_header).(ConcurrentFast.Node.LeftmostPtr')) by congruence.
    iCombine "Hcaller Hprotected" as "Hstate".
    iMod (ghost_var_update new with "Hstate") as "Hstate". (* iMod changes the proof-only state token to the abstract state after the insertion *)
    iEval (rewrite -Qp.half_half) in "Hstate".
    iDestruct (ghost_var_split with "Hstate") as "[Hcaller Hprotected]".
    iApply (wp_FASTInsert_forward_remainder node_param key_param ptr_param addr marker (* iApply uses wp_FASTInsert_forward_remainder, which shows that from sentinel preparation through return, complete the abstract insertion and preserve forward progress *)
      (fun state => ghost_var γ (1/2) state) old new image key ptr Hentry Hmarker Hroom Hstep Hfresh_marker
      with "[$Hatomic $Hsync $Hmutex $Hlocked $Hprotected $Hnode $Hkey $Hptr $Himage]").
    iNext. iIntros "%Hresult". destruct Hresult as (after & Hafter & Hprogress).
    iApply ("HΦ" $! true new image after). iFrame. done.
Qed.
End ForwardInsert.

Definition reader_direction (image : reader_image) : w64 := (* read the search direction flag from an image *)
  image.(reader_header).(ConcurrentFast.Node.SearchDirFlag').

Lemma insert_observation_direction_le before after : (* {an observation step between two images} compare direction counters {the unsigned direction counter cannot decrease} *)
  insert_observation_step before after ->
  (uint.Z (reader_direction before) <= uint.Z (reader_direction after))%Z.
Proof.
  unfold reader_direction. (* unfold exposes the counter comparison used in both observation cases *)
  intros [Hprogress|Hchanged].
  - rewrite (forward_direction_fixed _ _ Hprogress). lia.
  - lia.
Qed.

Lemma forward_guard_keeps_slot_initialized at_guard at_key index ptr : (* {a non-nil right-pointer guard and forward progress to a later image} guarded slot lookup {the slot remains occupied and has a readable key in the later image} *)
  forward_insert_progress at_guard at_key ->
  read_right_ptr at_guard index = Some ptr ->
  ptr ≠ null ->
  occupied_slot at_key index ∧ exists key, read_key at_key index = Some key.
Proof.
  intros Hprogress Hread Hnonnull.
  assert (Hoccupied : occupied_slot at_guard index) by (exists ptr; auto).
  pose proof (forward_occupied_persists _ _ Hprogress _ Hoccupied) as Hinitialized.
  split; first exact Hinitialized.
  by apply occupied_slot_key. (* apply uses occupied_slot_key, which shows that a slot with a non-nil pointer also has a readable key *)
Qed.

(** the initial and final direction samples of an accepted attempt bound
    the direction at both loads. The observation relation composes across
    any number of insert stores between those loads. At the key load the
    slot is inside the occupied prefix, so the key participates in the
    reader's ordering facts, including when the slot is masked *)
Lemma forward_guarded_key_read state scan_start at_guard at_key scan_end index ptr : (* {a successful non-nil guard, ordered observations, and equal direction samples at the ends of the scan} guarded key read {the later key is readable at a slot before the sentinel} *)
  insert_observation_step scan_start at_guard ->
  insert_observation_step at_guard at_key ->
  insert_observation_step at_key scan_end ->
  reader_direction scan_start = reader_direction scan_end ->
  reader_view_wf state at_key ->
  read_right_ptr at_guard index = Some ptr ->
  ptr ≠ null ->
  exists sentinel key,
    read_right_ptr at_key sentinel = Some null ∧
    (index < sentinel)%nat ∧ read_key at_key index = Some key.
Proof.
  intros Hstart Hreads Hend Haccepted Hview Hread Hnonnull.
  pose proof (insert_observation_direction_le _ _ Hstart) as Hfirst. (* pose proof uses insert_observation_direction_le, which shows that an observation step never decreases the unsigned direction counter *)
  pose proof (insert_observation_direction_le _ _ Hreads) as Hmiddle.
  pose proof (insert_observation_direction_le _ _ Hend) as Hlast.
  assert (Hsame : reader_direction at_guard = reader_direction at_key).
  { apply word.unsigned_inj. rewrite Haccepted in Hfirst. lia. }
  pose proof (insert_observation_same_direction _ _ Hreads Hsame) as Hprogress. (* pose proof uses insert_observation_same_direction, which shows that if the direction is unchanged across an observation step, the two images satisfy forward progress *)
  destruct (forward_guard_keeps_slot_initialized _ _ _ _ Hprogress Hread Hnonnull)
    as (Hoccupied & key & Hkey).
  destruct (reader_view_occupied_prefix _ _ Hview) as (sentinel & Hsentinel & Hprefix). (* destruct uses reader_view_occupied_prefix for the characterization of occupied slots as those before the sentinel *)
  exists sentinel, key. split; first exact Hsentinel.
  split; [by apply Hprefix | exact Hkey].
Qed.

Section ForwardSearchLoads. (* prove the atomic pointer load used by forward search *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ForwardSearchSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ForwardSearchSemantics". (* use the named assumptions as the default for proofs in this section *)

(** the actual Go pointer helper reads one word. Its accessor can close
    the shared invariant at that load, before the scan reads another word *)
Lemma wp_loadRecordPtr (record : loc) dq (Φ : goose_lang.val -> iProp Σ) : (* {initialized atomics and an accessor supplying a share of the pointer cell} loadRecordPtr {returns the sampled pointer and gives the share back to the accessor} *)
  is_pkg_init New.code.sync.atomic.pkg_id.atomic -∗
  (|={⊤,∅}=> ▷ ∃ (ptr : loc),
    record.[ConcurrentFast.Record.t, "Ptr"] ↦{dq} ptr ∗
    (record.[ConcurrentFast.Record.t, "Ptr"] ↦{dq} ptr ={∅,⊤}=∗ Φ #ptr)) -∗
  WP @! ConcurrentFast.loadRecordPtr #record {{ Φ }}.
Proof.
  iIntros "#Hatomic Haccess".
  wp_func_call. wp_call. wp_auto.
  wp_apply (wp_LoadPointer with "[$Hatomic]"). (* wp_apply uses wp_LoadPointer for the atomic pointer load, preserving the current heap share *)
  iMod "Haccess" as (ptr) "[>Hptr Hclose]". (* iMod restores the invariant through its closing continuation *)
  iModIntro. iNext. iExists ptr. iFrame "Hptr".
  iIntros "Hptr". iMod ("Hclose" with "Hptr") as "HΦ".
  iModIntro. wp_auto. iExact "HΦ".
Qed.
End ForwardSearchLoads.

Definition binding_at_or_after image index key ptr : Prop := (* say that a binding is visible somewhere at or beyond the given index *)
  exists position, (index <= position)%nat /\ visible_binding image position key ptr.

Lemma binding_at_or_after_advances before after index key ptr : (* {a visible binding at or beyond the index and forward progress} track that binding {it remains at or beyond the index in the later image} *)
  forward_insert_progress before after ->
  binding_at_or_after before index key ptr ->
  binding_at_or_after after index key ptr.
Proof.
  intros Hprogress (position & Hindex & Hbinding).
  destruct (forward_binding_moves_right _ _ Hprogress _ _ _ Hbinding) as (next & Hnext & Hvisible).
  exists next. split; [lia | exact Hvisible]. (* exists and split keep the moved binding as a witness, and lia composes its old and new index bounds *)
Qed.

Local Lemma visible_binding_occupied image index key ptr : (* {a visible binding at the slot} occupied-slot check {the slot is occupied} *)
  visible_binding image index key ptr -> occupied_slot image index.
Proof. intros (_ & _ & Hright & Hnonnull & _). exists ptr. auto. Qed. (* intros and exists reuse the visible binding’s non-nil right pointer as the witness for occupancy *)

Lemma forward_nil_guard_excludes_later_binding state image index key ptr : (* {a well-formed view and a nil right pointer at the index} nil guard {no binding is visible at or beyond that index} *)
  reader_view_wf state image -> read_right_ptr image index = Some null ->
  ~ binding_at_or_after image index key ptr.
Proof.
  intros Hview Hnil (position & Hindex & Hvisible).
  destruct Hvisible as (left & _ & Hptr & Hnonnull & _). (* destruct exposes the visible binding’s non-nil right pointer, which disagrees with the nil suffix *)
  apply Hnonnull. eapply reader_view_nil_suffix; eauto.
Qed.

Lemma forward_skip_different_key image index query ptr observed : (* {a binding at or beyond the current index and a different key read at that index} skip the slot {the binding is visible strictly beyond the index} *)
  binding_at_or_after image index query ptr -> read_key image index = Some observed ->
  observed ≠ query -> binding_at_or_after image (S index) query ptr.
Proof.
  intros (position & Hindex & Hvisible) Hkey Hdiff.
  exists position. split; last exact Hvisible.
  destruct (decide (index = position)) as [-> | Hne]; last lia. (* destruct checks whether the known binding is at the current slot; the unequal query key rules this out *)
  destruct Hvisible as (_ & Hread & _). congruence.
Qed.

(** monotonicity applies to every occupied slot, including a masked one.
    If an initially occupied slot passes the key recheck, its key was
    the same at both intervening pointer loads *)
Lemma forward_key_stable_at_sample first middle last index key : (* {an initially occupied slot, forward progress through three samples, and the same key at the first and last} intermediate key read {the intermediate sample has the same key at that slot} *)
  forward_insert_progress first middle ->
  forward_insert_progress middle last ->
  occupied_slot first index ->
  read_key first index = Some key ->
  read_key last index = Some key ->
  occupied_slot middle index ∧ read_key middle index = Some key.
Proof.
  intros Hfirst Hlast Hoccupied Hkey Hrecheck.
  pose proof (forward_occupied_persists _ _ Hfirst _ Hoccupied) as Hmiddle.
  split; first exact Hmiddle.
  destruct (occupied_slot_key _ _ Hmiddle) as (middle_key & Hmiddle_key). (* destruct uses occupied_slot_key, which shows that a slot with a non-nil pointer also has a readable key *)
  pose proof (forward_key_decreases _ _ Hfirst _ _ _ Hoccupied Hkey Hmiddle_key) as Hle.
  pose proof (forward_key_decreases _ _ Hlast _ _ _ Hmiddle Hmiddle_key Hrecheck) as Hge.
  assert (middle_key = key) by (apply word.unsigned_inj; lia). congruence.
Qed.

Local Definition slot_image (marker : loc) (records : list ConcurrentFast.Record.t) : reader_image := (* build an image with just the marker and record values needed for reasoning about slot reads *)
  image_with_records (ConcurrentFast.Node.mk marker (zero_val _) null (zero_val _) (W64 0) (W64 0) (W64 0)) records.

Local Lemma decode_one_binding marker records index key ptr : (* {a visible binding and nil pointers from the first sentinel onward} valid_pairs {the decoded list contains the visible binding} *)
  let image := slot_image marker records in
  (forall i j value, (i <= j)%nat ->
    read_right_ptr image i = Some null -> read_right_ptr image j = Some value -> value = null) ->
  visible_binding image index key ptr ->
  In (key, ptr) (WDFastSpec.valid_pairs marker (map durability_record records)).
Proof.
  revert marker index.
  induction records as [|[first_key first_ptr] rest IH]; intros marker [|index] image Hsuffix Hvisible; (* induction follows the decoder to the visible slot and shows its pair appears in the decoded list *)
    destruct Hvisible as (left & Hkey & Hptr & Hnonnull & Hleft & Hdistinct).
  - discriminate.
  - unfold read_right_ptr, image, slot_image, image_with_records in Hptr.
    cbn [reader_records] in Hptr. rewrite nth_error_nil in Hptr. discriminate.
  - change (Some first_key = Some key) in Hkey.
    change (Some first_ptr = Some ptr) in Hptr.
    change (Some marker = Some left) in Hleft.
    injection Hkey as <-. injection Hptr as <-. injection Hleft as <-. (* injection derives equality of the arguments to the matching constructors *)
    change (In (first_key, first_ptr) (WDFastSpec.valid_pairs marker
      (DurabilityFast.Record.mk first_key first_ptr :: map durability_record rest))).
    rewrite WDFastSpec.valid_pairs_different_pointers; simpl; auto. (* rewrite uses WDFastSpec.valid_pairs_different_pointers for the decoder rule that retains a visible record *)
  - assert (Hfirst : first_ptr ≠ null).
    { intros Hnil. apply Hnonnull. eapply (Hsuffix O (S index) ptr); [lia | | exact Hptr].
      change (Some first_ptr = Some null). by rewrite Hnil. }
    assert (Htail : visible_binding (slot_image first_ptr rest) index key ptr).
    {
      exists left. repeat split; try assumption.
      destruct index; exact Hleft.
    }
    assert (Hsuffix' : forall i j value, (i <= j)%nat ->
      read_right_ptr (slot_image first_ptr rest) i = Some null ->
      read_right_ptr (slot_image first_ptr rest) j = Some value -> value = null).
    { intros i j value Hij Hi Hj. eapply (Hsuffix (S i) (S j)); [lia | exact Hi | exact Hj]. }
    pose proof (IH first_ptr index Hsuffix' Htail) as Hdecode.
    change (In (key, ptr) (WDFastSpec.valid_pairs marker
      (DurabilityFast.Record.mk first_key first_ptr :: map durability_record rest))).
    destruct (decide (marker = first_ptr)). (* destruct takes the two cases of the tested proposition and records their hypotheses *)
    + by rewrite WDFastSpec.valid_pairs_equal_pointers. (* rewrite uses WDFastSpec.valid_pairs_equal_pointers for the decoder rule that skips a record masked by equal pointers *)
    + rewrite WDFastSpec.valid_pairs_different_pointers; simpl; auto.
Qed.

Lemma visible_binding_in_state state image index key ptr : (* {a well-formed reader image with a visible binding} decode the image {the represented abstract state contains the binding} *)
  reader_view_wf state image ->
  visible_binding image index key ptr ->
  In (key, ptr) state.(WDFastSpec.node_valid_pairs).
Proof.
  destruct image as [[marker lock sibling slots count capacity direction] records].
  intros Hview Hbinding.
  pose proof (reader_view_represents _ _ Hview) as (_ & _ & _ & _ & Hdecode & _).
  rewrite <- Hdecode.
  apply (decode_one_binding marker records index key ptr); last (destruct index; exact Hbinding). (* apply uses decode_one_binding, which shows that a visible slot appears in the decoded pairs if pointers stay nil after the first sentinel *)
  exact (reader_view_nil_suffix _ _ Hview).
Qed.

Local Lemma decode_has_visible_binding marker records key ptr : (* {a pair in the decoded record list} locate the visible slot {the pair is visible at some physical index} *)
  In (key, ptr) (WDFastSpec.valid_pairs marker (map durability_record records)) ->
  exists index, visible_binding (slot_image marker records) index key ptr.
Proof.
  revert marker.
  induction records as [|[first_key first_ptr] rest IH]; intros marker Hpair; first contradiction. (* induction follows the decoder to the physical slot that contributes the pair *)
  change (In (key, ptr) (WDFastSpec.valid_pairs marker
    (DurabilityFast.Record.mk first_key first_ptr :: map durability_record rest))) in Hpair.
  destruct (decide (first_ptr = null)) as [Hnil|Hnonnull]. (* destruct separates the nil and non-nil pointer cases *)
  { rewrite WDFastSpec.valid_pairs_nil_right_pointer in Hpair; [contradiction | exact Hnil]. } (* rewrite uses WDFastSpec.valid_pairs_nil_right_pointer for the decoder stopping rule at a nil right pointer *)
  assert (Hlift : forall index, visible_binding (slot_image first_ptr rest) index key ptr ->
    visible_binding (slot_image marker (ConcurrentFast.Record.mk first_key first_ptr :: rest)) (S index) key ptr).
  {
    intros index (left & Hkey & Hptr & Hnonzero & Hleft & Hdistinct).
    exists left. repeat split; try assumption. destruct index; exact Hleft.
  }
  destruct (decide (marker = first_ptr)) as [Hequal|Hdiff].
  - rewrite WDFastSpec.valid_pairs_equal_pointers in Hpair; try assumption. (* rewrite uses WDFastSpec.valid_pairs_equal_pointers for the decoder rule that skips a record masked by equal pointers *)
    destruct (IH _ Hpair) as (i & Hi). exists (S i). by apply Hlift.
  - rewrite WDFastSpec.valid_pairs_different_pointers in Hpair; try assumption. (* rewrite uses WDFastSpec.valid_pairs_different_pointers for the decoder rule that retains a visible record *)
    destruct Hpair as [Heq | Htail].
    + inversion Heq. subst key ptr. exists O, marker. repeat split; auto.
    + destruct (IH _ Htail) as (i & Hi). exists (S i). by apply Hlift.
Qed.

Lemma state_binding_is_visible state image key ptr : (* {a well-formed reader image and a pair in its abstract state} locate the visible binding {the pair is visible at some occupied slot} *)
  reader_view_wf state image ->
  In (key, ptr) state.(WDFastSpec.node_valid_pairs) ->
  binding_at_or_after image O key ptr.
Proof.
  destruct image as [[marker lock sibling slots count capacity direction] records].
  intros Hview Hpair.
  pose proof (reader_view_represents _ _ Hview) as (_ & _ & _ & _ & Hdecode & _).
  rewrite <- Hdecode in Hpair.
  destruct (decode_has_visible_binding marker records _ _ Hpair) as (index & Hbinding). (* destruct uses decode_has_visible_binding, which shows that each decoded pair has a slot where it is visible *)
  exists index. split; first lia. destruct index; exact Hbinding.
Qed.

Local Definition location_eq_dec (ptr value : loc) : {ptr = value} + {ptr ≠ value} := decide (ptr = value). (* provide a decision procedure for equality of heap locations *)

Local Lemma pointer_shape_count (ptrs : list loc) ptr : (* {a distinct pointer list or one with a single adjacent duplicate} count pointer occurrences {each pointer occurs at most twice} *)
  (NoDup ptrs ∨ exists prefix dup tail, ptrs = prefix ++ dup :: dup :: tail ∧ NoDup (prefix ++ dup :: tail)) ->
  (List.count_occ location_eq_dec ptrs ptr <= 2)%nat.
Proof.
  intros [Hdistinct | (prefix & dup & tail & -> & Hdistinct)].
  - pose proof ((proj1 (List.NoDup_count_occ location_eq_dec _))
      ((proj1 (NoDup_ListNoDup _)) Hdistinct) ptr). lia.
  - pose proof ((proj1 (List.NoDup_count_occ location_eq_dec _))
      ((proj1 (NoDup_ListNoDup _)) Hdistinct) ptr) as Hcount.
    rewrite !List.count_occ_app in Hcount |- *. simpl. (* rewrite splits occurrence counts across the concatenations, exposing the effect of the adjacent duplicate *)
    simpl in Hcount.
    destruct (location_eq_dec dup ptr); lia.
Qed.

Local Lemma three_adjacent_pointers_count (ptrs : list loc) ptr index : (* {the same pointer at three consecutive indices} count pointer occurrences {the pointer occurs at least three times} *)
  nth_error ptrs index = Some ptr ->
  nth_error ptrs (S index) = Some ptr ->
  nth_error ptrs (S (S index)) = Some ptr ->
  (3 <= List.count_occ location_eq_dec ptrs ptr)%nat.
Proof.
  revert index.
  induction ptrs as [|first rest IH]; intros [|index] Hfirst Hsecond Hthird. (* induction counts the three equal pointer entries at consecutive indices *)
  - discriminate.
  - rewrite nth_error_nil in Hfirst. discriminate.
  - destruct rest as [|second [|third rest]]; try discriminate.
    cbn [nth_error] in Hfirst, Hsecond, Hthird.
    injection Hfirst as ->. injection Hsecond as ->. injection Hthird as ->. (* injection derives equality of the arguments to the matching constructors *)
    cbn [List.count_occ]. destruct (location_eq_dec ptr ptr); [lia | contradiction].
  - specialize (IH index Hfirst Hsecond Hthird).
    cbn [List.count_occ]. destruct (location_eq_dec first ptr); lia.
Qed.

Local Lemma reader_occupied_pointer_list state image : (* {a well-formed reader image} collect the marker and occupied pointers {the list accounts for non-nil left-pointer reads and contains at most two copies of each pointer} *)
  reader_view_wf state image ->
  exists ptrs,
    (forall ptr, (List.count_occ location_eq_dec ptrs ptr <= 2)%nat) ∧
    (forall index ptr, read_left_ptr image index = Some ptr -> ptr ≠ null ->
       nth_error ptrs index = Some ptr).
Proof.
  intros Hview.
  destruct (reader_view_represents _ _ Hview)
    as (_ & _ & _ & _ & _ & entries & sentinel & unused & Hrecords & Hnil & Hoccupied & Hshape).
  set (ptrs := image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') :: map DurabilityFast.Record.Ptr' entries).
  exists ptrs. split; first (intros ptr; by apply pointer_shape_count). (* apply uses pointer_shape_count, which shows that if the pointer list is distinct except for at most one adjacent repeat, any pointer occurs at most twice *)
  intros [|index] ptr Hread Hnonnull; first exact Hread.
  change (read_right_ptr image index = Some ptr) in Hread.
  assert (Hlook : forall i,
      option_map DurabilityFast.Record.Ptr'
        (nth_error (map durability_record image.(reader_records)) i) = read_right_ptr image i).
  { intros. unfold read_right_ptr. rewrite nth_error_map. destruct (nth_error image.(reader_records) i); reflexivity. } (* destruct separates the record returned by lookup from the missing-index case *)
  assert (Hsentinel : read_right_ptr image (length entries) = Some null).
  { rewrite <- Hlook, Hrecords, nth_error_app2 by lia.
    rewrite Nat.sub_diag. exact (f_equal Some Hnil). }
  assert (Hindex : (index < length entries)%nat).
  {
    destruct (decide (index < length entries)%nat) as [Hlt|Hge]; first exact Hlt. (* destruct distinguishes indices before the slot from indices in the remainder of the list *)
    exfalso. apply Hnonnull.
    eapply (reader_view_nil_suffix _ _ Hview (length entries) index ptr); eauto; lia.
  }
  rewrite <- Hlook, Hrecords, nth_error_app1 in Hread by lia.
  change (nth_error (map DurabilityFast.Record.Ptr' entries) index = Some ptr).
  by rewrite nth_error_map.
Qed.

(** equal non-nil pointers on either side of slot [S i] mean that the
    previous slot is a visible binding to that pointer. A second mask
    immediately to its left would require three copies of the pointer *)
Local Lemma masked_slot_previous_visible state image i ptr : (* {a well-formed view with equal non-nil neighboring pointers at the slot after index i} inspect the preceding slot {a binding to that pointer is visible at index i} *)
  reader_view_wf state image ->
  read_left_ptr image (S i) = Some ptr ->
  read_right_ptr image (S i) = Some ptr ->
  ptr ≠ null ->
  exists key, visible_binding image i key ptr.
Proof.
  intros Hview Hleft Hright Hnonnull.
  assert (Hoccupied : occupied_slot image i) by (exists ptr; auto).
  destruct (occupied_slot_cases _ _ i Hview Hoccupied) as [(key & value & Hvisible) | Hmasked]. (* destruct uses occupied_slot_cases, which shows that an occupied slot either exposes a binding or is hidden by equal neighboring pointers *)
  - pose proof Hvisible as (_ & _ & Hptr & _).
    change (read_right_ptr image i = Some ptr) in Hleft.
    rewrite Hleft in Hptr. injection Hptr as <-. by exists key. (* injection derives equality of the arguments to the matching constructors *)
  - destruct Hmasked as (value & _ & Hleft_i & Hright_i).
    change (read_right_ptr image i = Some ptr) in Hleft.
    rewrite Hleft in Hright_i. injection Hright_i as <-.
    destruct (reader_occupied_pointer_list _ _ Hview) as (ptrs & Hcount & Hlookup). (* destruct uses reader_occupied_pointer_list, which shows that the marker and occupied right pointers form a list with at most two copies of each pointer that accounts for every non-nil left-pointer read *)
    pose proof (Hlookup i ptr Hleft_i Hnonnull) as Hfirst.
    pose proof (Hlookup (S i) ptr Hleft Hnonnull) as Hsecond.
    pose proof (Hlookup (S (S i)) ptr Hright Hnonnull) as Hthird.
    pose proof (three_adjacent_pointers_count _ _ _ Hfirst Hsecond Hthird). (* pose proof uses three_adjacent_pointers_count, which shows that a pointer repeated at three consecutive positions has at least three occurrences in the list *)
    specialize (Hcount ptr). lia.
Qed.

(** the corrected forward branch observes the current slot's pointer
    before reading the predecessor pointer. In the masked case, the
    returned pointer belonged to a visible predecessor. If that
    predecessor had a smaller key, it could neither pass the matching
    key nor stay in place and pass the inequality test *)
Lemma forward_right_first_hit state_right state_left at_first_key at_right at_left at_recheck (* {ordered forward samples, a matching key before and after the neighbor reads, and differing neighbors with a non-nil right pointer} right-first hit check {the sampled right pointer is bound to the query in the state at the right-pointer read} *)
    index query right left :
  reader_view_wf state_right at_right ->
  reader_view_wf state_left at_left ->
  forward_insert_progress at_first_key at_right ->
  forward_insert_progress at_right at_left ->
  forward_insert_progress at_left at_recheck ->
  occupied_slot at_first_key index ->
  read_key at_first_key index = Some query ->
  read_right_ptr at_right index = Some right ->
  read_left_ptr at_left index = Some left ->
  right ≠ null -> left ≠ right ->
  read_key at_recheck index = Some query ->
  In (query, right) state_right.(WDFastSpec.node_valid_pairs).
Proof.
  intros Hright_view Hleft_view Hfirst Hnext Hlast Hoccupied Hquery Hright Hleft
    Hnonnull Hdifferent Hrecheck.
  pose proof (forward_insert_progress_trans _ _ _ Hnext Hlast) as Hright_recheck. (* pose proof uses forward_insert_progress_trans for transitivity of forward progress across successive images *)
  pose proof (forward_insert_progress_trans _ _ _ Hfirst Hnext) as Hfirst_left.
  destruct (forward_key_stable_at_sample _ _ _ _ _ Hfirst Hright_recheck Hoccupied Hquery Hrecheck)
    as (Hright_occupied & Hkey_right).
  destruct (forward_key_stable_at_sample _ _ _ _ _ Hfirst_left Hlast Hoccupied Hquery Hrecheck)
    as (Hleft_occupied & Hkey_left).
  destruct (occupied_slot_cases _ _ index Hright_view Hright_occupied)
    as [(key & value & Hbinding) | (value & _ & Hmasked_left & Hmasked_right)].
  - pose proof Hbinding as (_ & Hkey' & Hright' & _).
    rewrite Hkey_right in Hkey'. injection Hkey' as <-. (* injection derives equality of the arguments to the matching constructors *)
    rewrite Hright in Hright'. injection Hright' as <-.
    eapply visible_binding_in_state; eauto. (* eapply uses visible_binding_in_state, which shows that a visible binding belongs to the abstract state represented by the reader image *)
  - rewrite Hright in Hmasked_right. injection Hmasked_right as <-.
    destruct index as [|i].
    + pose proof (forward_leftmost_fixed _ _ Hnext). congruence.
    + destruct (masked_slot_previous_visible _ _ _ _ Hright_view Hmasked_left Hright Hnonnull)
        as (key & Hbinding).
      destruct (decide (key = query)) as [-> | Hneq]. (* destruct takes the two cases of the tested proposition and records their hypotheses *)
      * eapply visible_binding_in_state; eauto.
      * exfalso.
        pose proof Hbinding as (_ & Hread_key & _).
        pose proof (reader_view_keys_ordered _ _ Hright_view i (S i) key query ltac:(lia)
          (visible_binding_occupied _ _ _ _ Hbinding) Hright_occupied Hread_key Hkey_right) as Horder.
        assert (Hlt : (uint.Z key < uint.Z query)%Z).
        { destruct (decide (uint.Z key = uint.Z query)) as [Heq|Hne]; last lia.
          apply word.unsigned_inj in Heq. contradiction. }
        destruct (forward_binding_moves_right _ _ Hnext _ _ _ Hbinding)
          as (position & Hposition & Hbinding_left).
        pose proof Hbinding_left as (prev & Hread_key' & Hright' & _).
        destruct (decide (i = position)) as [<- | Hother].
        -- change (read_right_ptr at_left i = Some left) in Hleft. congruence.
        -- assert (Hge : (S i <= position)%nat) by lia.
           destruct (decide (S i = position)) as [<- | Hlater]; first congruence.
           pose proof (reader_view_keys_ordered _ _ Hleft_view (S i) position query key ltac:(lia)
             Hleft_occupied (visible_binding_occupied _ _ _ _ Hbinding_left) Hkey_left Hread_key').
           lia.
Qed.

Lemma forward_skip_equal_pointers at_right at_left index key ptr value : (* {forward progress from the right sample to the left sample and a pending binding at or beyond the slot} skip equal sampled pointers {the pending binding is visible strictly past that slot in the later image} *)
  forward_insert_progress at_right at_left ->
  binding_at_or_after at_right index key ptr ->
  read_right_ptr at_right index = Some value ->
  read_left_ptr at_left index = Some value ->
  binding_at_or_after at_left (S index) key ptr.
Proof.
  intros Hprogress (position & Hindex & Hbinding) Hright Hleft.
  destruct (decide (index = position)) as [-> | Hother]. (* destruct takes the two cases of the tested proposition and records their hypotheses *)
  - pose proof Hbinding as (_ & _ & Hptr & _).
    rewrite Hright in Hptr. injection Hptr as <-. (* injection derives equality of the arguments to the matching constructors *)
    destruct (forward_binding_moves_right _ _ Hprogress _ _ _ Hbinding)
      as (next & Hnext & Hvisible).
    exists next. split; last exact Hvisible.
    destruct (decide (position = next)) as [-> | Hne]; last lia.
    destruct Hvisible as (left & _ & _ & _ & Hleft' & Hdiff). congruence.
  - eapply binding_at_or_after_advances; first exact Hprogress. (* eapply uses binding_at_or_after_advances, which shows that a binding at or beyond an index remains at or beyond it after forward progress *)
    exists position. split; [lia | exact Hbinding].
Qed.

From New.proof.sync Require Import atomic. (* use the proof rules for atomic loads, stores, and arithmetic *)

Section ForwardReader. (* prove the generated forward search using abstract contracts for its atomic loads *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ForwardReaderSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ForwardReaderSemantics". (* use the named assumptions as the default for proofs in this section *)

(** the observer is private to one search call. The shared-node proof
    supplies the read rules and the evidence of an observed image *)
Context (observe : reader_image -> iProp Σ). (* take a proof resource that records that the reader observed an image *)
Context (seen : WDFastSpec.State -> reader_image -> iProp Σ). (* take a proof resource that witnesses a particular abstract state and image *)

Definition forward_reader_layout slots marker state image : Prop := (* describe a well-formed forward image with the fixed slice, marker, and direction used by the reader *)
  reader_view_wf state image ∧
  image.(reader_header).(ConcurrentFast.Node.Records') = slots ∧
  read_left_ptr image O = Some marker ∧
  reader_direction image = W64 0 ∧
  sint.Z slots.(slice.len) = Z.of_nat (length image.(reader_records)).

Local Definition forward_read_sample {A} slots marker before (* a read result comes from a well-formed image that advances the previous observation and can itself be observed *)
    (project : reader_image -> option A) (result : A) : iProp Σ :=
  ∃ state after,
    ⌜forward_reader_layout slots marker state after ∧
      forward_insert_progress before after ∧ project after = Some result⌝ ∗
    observe after ∗ □ seen state after.

Definition forward_reader_loads (addr : loc) (slots : slice.t) (marker : loc) : iProp Σ := (* give the reader contracts for atomic loads of keys, record pointers, and the direction flag *)
  (□ (∀ before (index : nat),
    ⌜(Z.of_nat index < sint.Z slots.(slice.len))%Z⌝ -∗ observe before -∗
    WP @! ConcurrentFast.loadRecordPtr
      #(slice_index_ref ConcurrentFast.Record.t (Z.of_nat index) slots)
    {{ result, ∃ ptr : loc, ⌜result = #ptr⌝ ∗
      forward_read_sample slots marker before (fun i => read_right_ptr i index) ptr }}) ∗
   □ (∀ before (index : nat),
    ⌜(Z.of_nat index < sint.Z slots.(slice.len))%Z⌝ -∗ observe before -∗
    WP @! atomic.LoadUint64 #((slice_index_ref ConcurrentFast.Record.t (Z.of_nat index) slots)
      .[ConcurrentFast.Record.t, "Key"])
    {{ result, ∃ key : w64, ⌜result = #key⌝ ∗
      forward_read_sample slots marker before (fun i => read_key i index) key }}) ∗
   □ (∀ before, observe before -∗
    WP @! atomic.LoadUint64 #addr.[ConcurrentFast.Node.t, "SearchDirFlag"]
    {{ result, ⌜result = #(W64 0)⌝ ∗
      forward_read_sample slots marker before (fun i => Some (reader_direction i)) (W64 0) }}))%I.

Definition forward_search_answer (query : w64) (result : loc) : iProp Σ := (* a search answer has a witnessed state containing the returned binding or lacking the queried key on a miss *)
  ∃ state image, □ seen state image ∗
    ⌜if decide (result = null) then
        forall value, ~ In (query, value) state.(WDFastSpec.node_valid_pairs)
      else In (query, result) state.(WDFastSpec.node_valid_pairs)⌝.

Local Definition forward_search_for_code : goose_lang.expr := (* extract the generated forward search loop *)
  ltac:(let code := eval unfold ConcurrentFast.LockFreeSearchⁱᵐᵖˡ in ConcurrentFast.LockFreeSearchⁱᵐᵖˡ in
    match code with
    | context[App (App (App (Val (@do_for _ _)) ?cond) ?body) ?post] =>
      lazymatch cond with context[@ConcurrentFast.loadRecordPtr _ _] =>
        exact (App (App (App (Val do_for) cond) body) post)
      end
    end).

Local Definition forward_search_candidate_code : goose_lang.expr := (* extract the branch that checks a slot after its key matches the query *)
  ltac:(let loop := eval unfold forward_search_for_code in forward_search_for_code in
    match loop with
    | context[If _ (App (Rec BAnon (BNamed "right") ?rest) ?alloc) _] =>
        exact (App (Rec BAnon (BNamed "right") rest) alloc)
    end).

Local Definition forward_search_neighbors_code : goose_lang.expr := (* extract the code that loads a candidate's neighboring pointers *)
  ltac:(let code := eval unfold forward_search_candidate_code in forward_search_candidate_code in
    match code with
    | context[If ?cond ?zero ?nonzero] =>
      lazymatch zero with context["LeftmostPtr"%go] => exact (If cond zero nonzero) end
    end).

Local Definition forward_search_subst (node_param key_param ret_param index_param : loc) (body : goose_lang.expr) := (* substitute the node, query, return value, and loop index locations into a search expression *)
  subst "node" (#node_param)%V (subst "key" (#key_param)%V
    (subst "ret" (#ret_param)%V (subst "i" (#index_param)%V body))).

Local Definition forward_search_neighbors (node_param index_param left_param right_param : loc) : goose_lang.expr := (* instantiate the neighbor-loading code with its local variable locations *)
  subst "left" (#left_param)%V (subst "right" (#right_param)%V
    (forward_search_subst node_param null null index_param forward_search_neighbors_code)).

Local Lemma wp_forward_search_neighbors addr slots marker node_param index_param left_param right_param (* {an in-bounds index, an observed image, and atomic load contracts} generated neighbor reads {stores the right and left pointers in the locals and supplies evidence of their ordered samples} *)
    index (word_index : w64) before :
  sint.Z word_index = Z.of_nat index ->
  (Z.of_nat index < sint.Z slots.(slice.len))%Z ->
  {{{ forward_reader_loads addr slots marker ∗
      addr.[ConcurrentFast.Node.t, "Records"] ↦□ slots ∗
      addr.[ConcurrentFast.Node.t, "LeftmostPtr"] ↦□ marker ∗
      node_param ↦ addr ∗ index_param ↦ word_index ∗ left_param ↦ null ∗ right_param ↦ null ∗
      observe before }}}
    forward_search_neighbors node_param index_param left_param right_param
  {{{ state_right at_right state_left at_left (right left : loc), RET execute_val;
      node_param ↦ addr ∗ index_param ↦ word_index ∗ left_param ↦ left ∗ right_param ↦ right ∗
      observe at_left ∗ □ seen state_right at_right ∗
      ⌜forward_reader_layout slots marker state_right at_right ∧
        forward_reader_layout slots marker state_left at_left ∧
        forward_insert_progress before at_right ∧ forward_insert_progress at_right at_left ∧
        read_right_ptr at_right index = Some right ∧ read_left_ptr at_left index = Some left⌝ }}}.
Proof.
  intros Hindex Hbound.
  iIntros (Φ) "(#Hreads & #Hslots & #Hmarker & Hnode & Hindex & Hleft & Hright & Hobs) HΦ".
  iDestruct "Hreads" as "(#Hptr_read & _ & _)".
  rewrite /forward_search_neighbors /forward_search_subst /forward_search_neighbors_code /=.
  wp_auto.
  case_bool_decide as Hzero. (* case_bool_decide splits the Boolean test and introduces its corresponding fact in each branch *)
  - assert (index = O) by word. subst index word_index.
    wp_pure. wp_auto. rewrite decide_True; last word.
    wp_auto.
    iPoseProof ("Hptr_read" $! before O with "[] Hobs") as "Hload".
    { iPureIntro. lia. }
    wp_apply (wp_wand with "Hload"). (* wp_apply with wp_wand connects the sampled load result to the reader’s next step *)
    iIntros (result) "(%right & -> & %state_right & %at_right & %Hsample & Hobs & #Hseen)".
    destruct Hsample as (Hlayout & Hprogress & Hptr).
    wp_auto.
    iApply ("HΦ" $! state_right at_right state_right at_right right marker).
    iFrame "∗#". iPureIntro.
    destruct Hlayout as (Hwf & Hslots & Hleft & Hdir & Hlen).
    repeat first [assumption | apply forward_insert_progress_refl | split]. (* apply uses forward_insert_progress_refl for reflexivity of progress when the image is unchanged *)
  - destruct index as [|index]; first (exfalso; apply Hzero; word).
    wp_pure. wp_auto. rewrite Hindex decide_True; last lia.
    wp_auto.
    iPoseProof ("Hptr_read" $! before (S index) with "[] Hobs") as "Hload".
    { iPureIntro. lia. }
    wp_apply (wp_wand with "Hload").
    iIntros (result) "(%right & -> & %state_right & %at_right & %Hrsample & Hobs & #Hseen)".
    destruct Hrsample as (Hright_layout & Hfirst & Hptr).
    wp_auto.
    assert (Hprevious : sint.Z (word.sub word_index (W64 1)) = Z.of_nat index) by word.
    rewrite Hprevious decide_True; last lia.
    wp_auto.
    iPoseProof ("Hptr_read" $! at_right index with "[] Hobs") as "Hload".
    { iPureIntro. lia. }
    wp_apply (wp_wand with "Hload").
    iIntros (result) "(%left & -> & %state_left & %at_left & %Hlsample & Hobs & _)".
    destruct Hlsample as (Hleft_layout & Hsecond & Hleft).
    wp_auto.
    iApply ("HΦ" $! state_right at_right state_left at_left right left).
    iFrame "∗#". iPureIntro. repeat first [assumption | split].
Qed.

Local Definition forward_cursor (start current : reader_image) (index : nat) (query : w64) : Prop := (* keep track of the rule that any binding present at the start remains at or beyond the scan cursor *)
  forall ptr, binding_at_or_after start O query ptr -> binding_at_or_after current index query ptr.

Local Lemma forward_cursor_advances start current next index query : (* {a cursor condition for the query and forward progress from the current image} advance the cursor observation {every pending binding remains at or beyond the same index in the later image} *)
  forward_insert_progress current next ->
  forward_cursor start current index query ->
  forward_cursor start next index query.
Proof. intros Hprogress Hcursor ptr Hin. eapply binding_at_or_after_advances; eauto. Qed. (* eapply uses binding_at_or_after_advances, which shows that a binding at or beyond an index remains at or beyond it after forward progress *)

Local Definition forward_search_candidate node_param key_param ret_param index_param (key_local : loc) : goose_lang.expr := (* instantiate the generated candidate check with the search's local variable locations *)
  subst "k" (#key_local)%V
    (forward_search_subst node_param key_param ret_param index_param forward_search_candidate_code).

Local Lemma wp_forward_search_candidate addr slots marker node_param key_param ret_param index_param key_local (* {an in-bounds occupied slot with a matching key sample, a valid cursor, and load resources} generated candidate check {advances the cursor or returns a hit with a witnessed abstract state} *)
    at_start at_key index (word_index query : w64) :
  sint.Z word_index = Z.of_nat index ->
  (Z.of_nat index < sint.Z slots.(slice.len))%Z ->
  occupied_slot at_key index ->
  read_key at_key index = Some query ->
  forward_cursor at_start at_key index query ->
  {{{ forward_reader_loads addr slots marker ∗
      addr.[ConcurrentFast.Node.t, "Records"] ↦□ slots ∗
      addr.[ConcurrentFast.Node.t, "LeftmostPtr"] ↦□ marker ∗
      node_param ↦ addr ∗ key_param ↦ query ∗ ret_param ↦ null ∗ index_param ↦ word_index ∗
      key_local ↦ query ∗ observe at_key }}}
    forward_search_candidate node_param key_param ret_param index_param key_local
  {{{ result, RET result;
      node_param ↦ addr ∗ key_param ↦ query ∗ index_param ↦ word_index ∗
      ((∃ latest, ⌜result = execute_val ∧ forward_cursor at_start latest (S index) query⌝ ∗
          ret_param ↦ null ∗ observe latest) ∨
       (∃ (latest : reader_image) (ptr : loc), ⌜result = break_val⌝ ∗ ret_param ↦ ptr ∗
          observe latest ∗ forward_search_answer query ptr)) }}}.
Proof.
  intros Hindex Hbound Hoccupied Hkey Hpending.
  iIntros (Φ) "(#Hreads & #Hslots & #Hmarker & Hnode & Hquery & Hret & Hindex & Hkey & Hobs) HΦ".
  rewrite /forward_search_candidate /forward_search_subst /forward_search_candidate_code /=.
  wp_pures. wp_alloc right_param as "Hright".
  wp_pures. wp_alloc left_param as "Hleft".
  wp_pures.
  wp_bind (forward_search_neighbors node_param index_param left_param right_param). (* wp_bind isolates the code that loads the candidate’s neighboring pointers so the surrounding code can be handled afterward *)
  iApply (wp_forward_search_neighbors addr slots marker node_param index_param left_param right_param (* iApply uses wp_forward_search_neighbors to execute the neighbor reads and relate their values to ordered reader samples *)
    index word_index at_key Hindex Hbound with "[$Hreads $Hslots $Hmarker $Hnode $Hindex $Hleft $Hright $Hobs]").
  iNext. iIntros (state_right at_right state_left at_left right left)
    "(Hnode & Hindex & Hleft & Hright & Hobs & #Hseen & %Hreads_done)".
  destruct Hreads_done as (Hright_layout & Hleft_layout & Hfirst & Hsecond & Hright & Hleft).
  assert (Hright_nonnull : right ≠ null).
  {
    destruct (forward_occupied_persists _ _ Hfirst _ Hoccupied) as (ptr & Hptr & Hnonzero).
    congruence.
  }
  iDestruct "Hreads" as "(_ & #Hkey_read & _)".
  wp_auto. rewrite (bool_decide_false _ Hright_nonnull).
  wp_auto.
  destruct (decide (left = right)) as [-> | Hdiff]. (* destruct takes the two cases of the tested proposition and records their hypotheses *)
  - rewrite bool_decide_true; last reflexivity.
    wp_pures. iApply "HΦ". iFrame "Hnode Hquery Hindex".
    iLeft. iExists at_left. iFrame. iPureIntro. split; first reflexivity.
    intros ptr Hbinding.
    eapply forward_skip_equal_pointers; [exact Hsecond | | exact Hright | exact Hleft]. (* eapply uses forward_skip_equal_pointers for advancing the cursor past a slot whose sampled neighboring pointers agree *)
    eapply forward_cursor_advances; [exact Hfirst | exact Hpending | exact Hbinding]. (* eapply uses forward_cursor_advances for the pending-binding condition at the later reader image *)
  - rewrite (bool_decide_false _ Hdiff).
    wp_auto. rewrite Hindex decide_True; last lia.
    wp_auto.
    iPoseProof ("Hkey_read" $! at_left index with "[] Hobs") as "Hload".
    { iPureIntro. lia. }
    wp_apply (wp_wand with "Hload"). (* wp_apply with wp_wand connects the sampled load result to the reader’s next step *)
    iIntros (result) "(%observed_key & -> & %state_last & %at_last & %Hsample & Hobs & _)".
    destruct Hsample as (_ & Hlast & Hread).
    wp_auto.
    case_bool_decide as Hchecked. (* case_bool_decide splits the Boolean test and introduces its corresponding fact in each branch *)
    + subst observed_key.
      assert (Hpair : In (query, right) state_right.(WDFastSpec.node_valid_pairs)).
      {
        eapply (forward_right_first_hit _ state_left at_key at_right at_left at_last index query right left); (* eapply uses forward_right_first_hit for the hit witness at the time the right pointer was sampled *)
          try assumption; [exact (proj1 Hright_layout) | exact (proj1 Hleft_layout)].
      }
      wp_auto. iApply "HΦ". iFrame "Hnode Hquery Hindex".
      iRight. iExists at_last, right. iFrame. iSplit; first done.
      iExists state_right, at_right. iFrame "#". iPureIntro.
      rewrite decide_False; assumption.
    + wp_pures. iApply "HΦ". iFrame "Hnode Hquery Hindex".
      iLeft. iExists at_last. iFrame. iPureIntro. split; first reflexivity.
      intros ptr Hbinding. eapply forward_skip_different_key; [|exact Hread|congruence]. (* eapply uses forward_skip_different_key, which shows that a binding for a different key must occur past the slot just examined *)
      eapply forward_cursor_advances; [exact Hlast | |exact Hbinding].
      eapply forward_cursor_advances; first exact Hsecond.
      eapply forward_cursor_advances; eauto.
Qed.

Local Lemma forward_nonnull_has_successor slots marker state image index ptr : (* {a valid reader layout and a non-nil right pointer at the index} successor bound {the next slot is still within the slice} *)
  forward_reader_layout slots marker state image ->
  read_right_ptr image index = Some ptr -> ptr ≠ null ->
  (Z.of_nat (S index) < sint.Z slots.(slice.len))%Z.
Proof.
  intros (Hview & _ & _ & _ & Hlen) Hread Hnonnull.
  assert (Hoccupied : occupied_slot image index) by (exists ptr; auto).
  destruct (reader_view_occupied_prefix _ _ Hview) as (sentinel & Hnil & Hprefix). (* destruct uses reader_view_occupied_prefix for the characterization of occupied slots as those before the sentinel *)
  apply Hprefix in Hoccupied.
  assert (Hinside : (sentinel < length image.(reader_records))%nat).
  {
    unfold read_right_ptr in Hnil.
    destruct (nth_error image.(reader_records) sentinel) eqn:Heq; last discriminate. (* destruct separates the record returned by lookup from the missing-index case *)
    apply nth_error_Some. congruence. (* apply uses nth_error_Some for the equivalence between a successful list lookup and an in-bounds index *)
  }
  lia.
Qed.

Local Definition forward_search_loop (node_param key_param ret_param index_param : loc) : goose_lang.expr := (* instantiate the generated forward loop with the search's local variable locations *)
  ltac:(let code := eval unfold forward_search_for_code in forward_search_for_code in
    lazymatch code with
    | App (App (App (Val (@do_for _ _)) (Rec BAnon BAnon ?cond))
        (Rec BAnon BAnon ?body)) (Rec BAnon BAnon ?post) =>
      let close := ltac:(fun code => constr:((#(func.mk BAnon BAnon
        (forward_search_subst node_param key_param ret_param index_param code)))%E)) in
      let cond := close cond in
      let body := close body in
      let post := close post in
      exact (App (App (App (Val do_for) cond) body) post)
    end).

Local Lemma wp_forward_search_loop addr slots marker node_param key_param ret_param index_param (* {a well-formed starting sample, initialized search locals, and atomic read contracts} generated forward search loop {returns an answer witness and the latest observed image} *)
    state_start at_start (query : w64) :
  forward_reader_layout slots marker state_start at_start ->
  {{{ forward_reader_loads addr slots marker ∗
      addr.[ConcurrentFast.Node.t, "Records"] ↦□ slots ∗
      addr.[ConcurrentFast.Node.t, "LeftmostPtr"] ↦□ marker ∗
      node_param ↦ addr ∗ key_param ↦ query ∗ ret_param ↦ null ∗ index_param ↦ (W64 0) ∗
      observe at_start ∗ □ seen state_start at_start }}}
    forward_search_loop node_param key_param ret_param index_param
  {{{ latest (ptr : loc), RET execute_val;
      node_param ↦ addr ∗ ret_param ↦ ptr ∗ observe latest ∗ forward_search_answer query ptr }}}.
Proof.
  intros Hstart.
  iIntros (Φ) "(#Hreads & #Hslots & #Hmarker & Hnode & Hquery & Hret & Hindex & Hobs & #Hseen_start) HΦ".
  iPoseProof "Hreads" as "Hload_rules".
  iDestruct "Hload_rules" as "(#Hptr_read & #Hkey_read & _)".
  assert (Hbound : (0 < sint.Z slots.(slice.len))%Z).
  {
    destruct Hstart as (Hview & _ & _ & _ & Hlen).
    destruct (reader_view_occupied_prefix _ _ Hview) as (sentinel & Hnil & _). (* destruct uses reader_view_occupied_prefix for the characterization of occupied slots as those before the sentinel *)
    unfold read_right_ptr in Hnil.
    destruct (nth_error at_start.(reader_records) sentinel) eqn:Heq; last discriminate.
    assert (sentinel < length at_start.(reader_records))%nat by (apply nth_error_Some; congruence).
    lia.
  }
  iAssert (∃ (index : nat) (wi : w64) (current : reader_image), (* iAssert records the current index, observed image, and the cursor condition for any still-pending binding *)
    "%Hindex" ∷ ⌜sint.Z wi = Z.of_nat index⌝ ∗
    "%Hbound" ∷ ⌜(Z.of_nat index < sint.Z slots.(slice.len))%Z⌝ ∗
    "%Hpending" ∷ ⌜forward_cursor at_start current index query⌝ ∗
    "Hnode" ∷ node_param ↦ addr ∗ "Hquery" ∷ key_param ↦ query ∗
    "Hret" ∷ ret_param ↦ null ∗ "Hindex" ∷ index_param ↦ wi ∗ "Hobs" ∷ observe current)%I
    with "[Hnode Hquery Hret Hindex Hobs]" as "HI".
  { iExists O, (W64 0), at_start. rewrite /named. iFrame. iPureIntro.
    unfold forward_cursor. intuition. }
  clear Hbound.
  rewrite /forward_search_loop /forward_search_subst /=.
  try wp_pures. wp_for "HI". (* wp_for uses the loop rule, establishing the body from the supplied loop invariant *)
  rewrite Hindex decide_True; last lia.
  wp_auto.
  iPoseProof ("Hptr_read" $! current index with "[] Hobs") as "Hload". (* iPoseProof specializes the pointer-load rule to sample the right pointer at the current index *)
  { iPureIntro. lia. }
  wp_apply (wp_wand with "Hload").
  iIntros (result) "(%guard & -> & %state_guard & %at_guard & %Hsample & Hobs & _)".
  destruct Hsample as (Hguard_layout & Hprogress & Hguard).
  assert (Hpending_guard : forward_cursor at_start at_guard index query) by
    (eapply forward_cursor_advances; eauto).
  destruct (decide (guard = null)) as [-> | Hguard_ne]. (* destruct splits the nil sentinel from the occupied-slot case *)
  - wp_pures.
    rewrite if_decide_false_eq_true if_decide_eq.
    iApply ("HΦ" $! at_guard null). iFrame.
    iExists state_start, at_start. iFrame "#". iPureIntro. (* iExists chooses the start image as the miss witness; the queried binding would have to remain at or beyond this sentinel *)
    intros ptr Hpair.
    apply (forward_nil_guard_excludes_later_binding state_guard at_guard index query ptr (* apply uses the nil guard to rule out any pending binding at or beyond the current index *)
      (proj1 Hguard_layout) Hguard).
    apply Hpending_guard. eapply state_binding_is_visible; [exact (proj1 Hstart) | exact Hpair].
  - wp_pures. rewrite (bool_decide_false _ Hguard_ne). wp_pures.
    rewrite if_decide_eq.
    pose proof (forward_nonnull_has_successor _ _ _ _ _ _ Hguard_layout Hguard Hguard_ne) as Hsuccessor.
    assert (Hnext_word : sint.Z (word.add wi (W64 1)) = Z.of_nat (S index)) by word.
    wp_auto. rewrite Hindex decide_True; last lia.
    wp_auto.
    iPoseProof ("Hkey_read" $! at_guard index with "[] Hobs") as "Hload". (* iPoseProof specializes the key-load rule to sample the key after the non-nil guard *)
    { iPureIntro. lia. }
    wp_apply (wp_wand with "Hload").
    iIntros (result) "(%key_word & -> & %state_key & %at_key & %Hsample & Hobs & _)".
    destruct Hsample as (_ & Hto_key & Hkey).
    assert (Hpending_key : forward_cursor at_start at_key index query) by
      (eapply forward_cursor_advances; eauto).
    assert (Hoccupied_key : occupied_slot at_key index) by (* assert uses the earlier non-nil guard and forward progress to keep the slot occupied at the key sample *)
      (eapply (proj1 (forward_guard_keeps_slot_initialized _ _ _ _ Hto_key Hguard Hguard_ne))).
    wp_auto.
    case_bool_decide as Hequal. (* case_bool_decide separates a candidate key match from a slot that can be skipped *)
    + subst key_word. wp_pure.
      iApply (wp_wand with "[Hnode Hquery Hret Hindex k Hobs]").
      {
        iApply (wp_forward_search_candidate addr slots marker node_param key_param ret_param index_param (* iApply uses wp_forward_search_candidate for the candidate check, yielding a witnessed hit or a cursor that advances *)
          k_ptr at_start at_key index wi query Hindex Hbound Hoccupied_key Hkey Hpending_key
          with "[$Hreads $Hslots $Hmarker $Hnode $Hquery $Hret $Hindex $k $Hobs]").
        iNext. iIntros (result) "Hchecked". iExact "Hchecked".
      }
      iIntros (result) "(Hnode & Hquery & Hindex & Hchecked)".
      iDestruct "Hchecked" as "[(%latest & %Hskip & Hret & Hobs) | (%latest & %ptr & -> & Hret & Hobs & Hanswer)]". (* iDestruct splits the candidate result into a skip that advances the cursor and a hit with a witness *)
      * destruct Hskip as (-> & Hskip).
        wp_for_post. (* wp_for_post uses the loop-post rule, returning to the next iteration with the reestablished invariant *)
        iFrame "HΦ". iExists (S index), (word.add wi (W64 1)), latest. rewrite /named.
        iFrame. done.
      * iApply wp_for_post_break. (* iApply uses wp_for_post_break for the loop-exit rule, transferring the break result to the continuation *)
        iApply ("HΦ" $! latest ptr). iFrame.
    + wp_pures. wp_for_post.
      assert (Hskip : forward_cursor at_start at_key (S index) query). (* assert advances the pending-binding condition past the slot with a different key *)
      { intros ptr Hbinding. eapply forward_skip_different_key; eauto. }
      iFrame "HΦ". iExists (S index), (word.add wi (W64 1)), at_key. rewrite /named.
      iFrame. done.
Qed.

Local Definition forward_search_attempt_code : goose_lang.expr := (* extract one forward search attempt, including its loop setup *)
  ltac:(let code := eval unfold ConcurrentFast.LockFreeSearchⁱᵐᵖˡ in ConcurrentFast.LockFreeSearchⁱᵐᵖˡ in
    match code with
    | context[App (App (App (Val (@do_for _ _)) ?cond) (Rec BAnon BAnon ?body)) ?post] =>
      lazymatch body with context[Var "prevSwitch"] => exact body end
    end).

Local Definition forward_search_attempt node_param key_param ret_param : goose_lang.expr := (* substitute the actual input and result locations into a forward search attempt *)
  forward_search_subst node_param key_param ret_param null forward_search_attempt_code.

Local Lemma wp_forward_search_attempt addr slots marker node_param key_param ret_param initial (query : w64) : (* {an initial observation and the forward reader's locals and load contracts} generated forward search attempt {returns a hit or miss with a witness and the latest observation} *)
  {{{ forward_reader_loads addr slots marker ∗
      addr.[ConcurrentFast.Node.t, "Records"] ↦□ slots ∗
      addr.[ConcurrentFast.Node.t, "LeftmostPtr"] ↦□ marker ∗
      node_param ↦ addr ∗ key_param ↦ query ∗ ret_param ↦ null ∗ observe initial }}}
    forward_search_attempt node_param key_param ret_param
  {{{ latest (ptr : loc), RET break_val;
      node_param ↦ addr ∗ ret_param ↦ ptr ∗ observe latest ∗ forward_search_answer query ptr }}}.
Proof.
  iIntros (Φ) "(#Hreads & #Hslots & #Hmarker & Hnode & Hquery & Hret & Hobs) HΦ".
  iPoseProof "Hreads" as "Hload_rules". iDestruct "Hload_rules" as "(_ & _ & #Hdirection)".
  rewrite /forward_search_attempt /forward_search_subst /forward_search_attempt_code /=.
  unfold New.code.math.math.MaxUint64.
  wp_auto.
  iPoseProof ("Hdirection" $! initial with "Hobs") as "Hload".
  wp_apply (wp_wand with "Hload"). (* wp_apply with wp_wand connects the sampled load result to the reader’s next step *)
  iIntros (result) "(-> & %state_start & %at_start & %Hsample & Hobs & #Hseen)".
  destruct Hsample as (Hstart & _ & _).
  wp_auto.
  wp_bind (do_for _ _ _). (* wp_bind isolates the generated loop, apart from the code that follows it so the surrounding code can be handled afterward *)
  iApply (wp_forward_search_loop addr slots marker node_param key_param ret_param i_ptr state_start at_start query (* iApply uses wp_forward_search_loop to run the forward loop and justify its result using the states observed by its loads *)
    Hstart with "[$Hreads $Hslots $Hmarker $Hnode $Hquery $Hret $i $Hobs $Hseen]").
  iNext. iIntros (latest ptr) "(Hnode & Hret & Hobs & Hanswer)".
  wp_auto.
  iPoseProof ("Hdirection" $! latest with "Hobs") as "Hload".
  wp_apply (wp_wand with "Hload").
  iIntros (result) "(-> & %state_final & %at_final & %Hsample & Hobs & _)".
  wp_pures. iApply ("HΦ" $! at_final ptr). iFrame.
Qed.

(** reader-only correctness for the actual generated Go call, given the
    observation rules for atomic loads. A hit is witnessed by the right
    pointer sample. A miss is witnessed by the first direction sample *)
Lemma wp_LockFreeSearch_forward addr slots marker initial (query : w64) : (* {atomic load contracts, fixed node fields, and an initial observation} LockFreeSearch {returns the pointer or nil and a nil sibling, with an abstract answer witness and the latest observed image} *)
  {{{ forward_reader_loads addr slots marker ∗
      addr.[ConcurrentFast.Node.t, "Records"] ↦□ slots ∗
      addr.[ConcurrentFast.Node.t, "LeftmostPtr"] ↦□ marker ∗
      addr.[ConcurrentFast.Node.t, "SiblingPtr"] ↦□ null ∗
      observe initial }}}
    @! ConcurrentFast.LockFreeSearch #addr #query
  {{{ (latest : reader_image) (ptr : loc), RET (#ptr, #null);
      observe latest ∗ forward_search_answer query ptr }}}.
Proof.
  iIntros (Φ) "(#Hreads & #Hslots & #Hmarker & #Hsibling & Hobs) HΦ".
  wp_func_call. wp_call. wp_auto.
  wp_bind (do_for _ _ _). (* wp_bind isolates the generated loop, apart from the code that follows it so the surrounding code can be handled afterward *)
  set (after_scan := (fun result : goose_lang.val =>
    ⌜result = execute_val⌝ ∗
    ∃ latest (ptr : loc), node_ptr ↦ addr ∗ ret_ptr ↦ ptr ∗
      observe latest ∗ forward_search_answer query ptr)%I).
  iApply (wp_wand _ _ _ after_scan with "[node key ret Hobs]").
  - set (loop_head := (node_ptr ↦ addr ∗ key_ptr ↦ query ∗ ret_ptr ↦ null ∗ observe initial)%I).
    iApply (wp_for loop_head with "[$node $key $ret $Hobs]"). (* iApply uses wp_for for the loop rule, establishing the body from the supplied loop invariant *)
    iModIntro. iIntros "(Hnode & Hquery & Hret & Hobs)".
    wp_pure. iApply wp_value. rewrite if_decide_eq. wp_pure.
    iApply (wp_forward_search_attempt addr slots marker node_ptr key_ptr ret_ptr initial query (* iApply uses wp_forward_search_attempt to run one forward search attempt and obtain an abstract witness for the result *)
      with "[$Hreads $Hslots $Hmarker $Hnode $Hquery $Hret $Hobs]").
    iNext. iIntros (latest ptr) "(Hnode & Hret & Hobs & Hanswer)".
    iApply wp_for_post_break. subst after_scan. iSplit; first done. (* iApply uses wp_for_post_break for the loop-exit rule, transferring the break result to the continuation *)
    iExists latest, ptr. iFrame.
  - iIntros (result) "(-> & %latest & %ptr & Hnode & Hret & Hobs & Hanswer)".
    wp_auto. case_bool_decide as Hret_null. (* case_bool_decide splits the nil and non-nil pointer cases *)
    + wp_auto. iApply ("HΦ" $! latest ptr). iFrame.
    + wp_auto. iApply ("HΦ" $! latest ptr). iFrame.
Qed.
End ForwardReader.


From New.ghost Require Import mono_list. (* use an append-only proof history with persistent witnesses for entries *)
From iris.bi.lib Require Import fractional. (* use Iris rules for splitting and combining ownership shares *)

Section SharedForwardImage. (* use shared heap ownership and an append-only history to justify the reader's atomic samples *)
Context `{hG : heapGS Σ, !ffi_semantics _ _, !allG Σ, !ghost_varG Σ reader_image}. (* assume a Goose heap model, external call semantics and proof-only variables for the current image *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection SharedImageSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "SharedImageSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition forward_record_words_share q (slot : loc) (record : ConcurrentFast.Record.t) : iProp Σ := (* describe a share of a record slot's key and pointer words *)
  (slot.[ConcurrentFast.Record.t, "Key"] ↦{#q} record.(ConcurrentFast.Record.Key') ∗
   slot.[ConcurrentFast.Record.t, "Ptr"] ↦{#q} record.(ConcurrentFast.Record.Ptr'))%I.

Local Definition forward_slots_share q slots (records : list ConcurrentFast.Record.t) : iProp Σ := (* describe a share of the words in every record slot *)
  [∗ list] index ↦ record ∈ records,
    forward_record_words_share q (slice_index_ref ConcurrentFast.Record.t (Z.of_nat index) slots) record.

Local Definition forward_mutable_share q addr slots (image : reader_image) : iProp Σ := (* combine shares of the mutable count and record words *)
  (addr.[ConcurrentFast.Node.t, "Cnt"] ↦{#q} image.(reader_header).(ConcurrentFast.Node.Cnt') ∗
    forward_slots_share q slots image.(reader_records))%I.

Local Instance forward_pointsto_fractional {V} `{!TypedPointsto (Σ := Σ) V} addr (v : V) : (* register that ownership of a typed heap cell can be split into shares *)
  Fractional (fun q => (addr ↦{#q} v)%I).
Proof. apply (fractional_of_dfractional (fun dq => typed_pointsto addr v dq)). Qed. (* apply uses fractional_of_dfractional for the fractional ownership rule for typed heap cells *)

Local Instance forward_mutable_fractional addr slots image : (* register that ownership of the mutable node image can be split into shares *)
  Fractional (fun q => forward_mutable_share q addr slots image).
Proof. rewrite /forward_mutable_share /forward_slots_share /forward_record_words_share. apply _. Qed. (* rewrite unfolds the mutable share into fractional ownership of the count and record fields *)

Local Lemma forward_mutable_half_split addr slots image : (* {full mutable-image ownership or two compatible half-shares} split or combine mutable-image ownership {full ownership is equivalent to the two half-shares} *)
  forward_mutable_share 1 addr slots image ⊣⊢
    forward_mutable_share (1/2) addr slots image ∗ forward_mutable_share (1/2) addr slots image.
Proof.
  pose proof (@fractional _ (fun q => forward_mutable_share q addr slots image) _
    (1/2)%Qp (1/2)%Qp) as Hsplit.
  by rewrite Qp.half_half in Hsplit. (* rewrite specializes the fractional splitting law to two one-half shares *)
Qed.

(** stores publish node images to the mono-list. Each retained
    image is related to the current image by the proved forward preorder *)
Local Definition forward_samples_below (past : list (WDFastSpec.State * reader_image)) (* require that each retained sample advances to the current image *)
    (image : reader_image) : Prop :=
  forall sample, sample ∈ past -> forward_insert_progress sample.2 image.

Local Lemma forward_samples_advance (past : list (WDFastSpec.State * reader_image)) state before after : (* {earlier samples advance to the before-image and the before-image advances to the after-image} extend the sample list {all prior samples and the before-image advance to the after-image} *)
  forward_samples_below past before ->
  forward_insert_progress before after ->
  forward_samples_below (past ++ [(state,before)]) after.
Proof.
  intros Hpast Hprogress sample Hin.
  apply elem_of_app in Hin as [Hin | Hin].
  - eapply forward_insert_progress_trans; [exact (Hpast sample Hin) | exact Hprogress]. (* eapply uses forward_insert_progress_trans for transitivity of forward progress across successive images *)
  - assert (sample = (state,before)) by set_solver. subst sample. exact Hprogress.
Qed.

Definition forward_seen γhistory (first : nat) (state : WDFastSpec.State) (image : reader_image) : iProp Σ := (* keep a witness that a state and image occur in the history at or after the reader's starting index *)
  ∃ index, ⌜(first <= index)%nat⌝ ∗ mono_list_idx_own γhistory index (state,image).

Definition forward_observe γhistory first image : iProp Σ := (* keep an observation of an image without naming its abstract state *)
  ∃ state, forward_seen γhistory first state image.

Local Definition forward_shared_body (addr : loc) (slots : slice.t) (marker : loc) (* store half of the mutable heap, the current image, and the full ordered sample history together *)
    γimage γhistory : iProp Σ :=
  ∃ (state : WDFastSpec.State) (image : reader_image) past,
    ⌜forward_reader_layout slots marker state image ∧ forward_samples_below past image⌝ ∗
    forward_mutable_share (1/2) addr slots image ∗ ghost_var γimage (1/2) image ∗
    mono_list_auth_own γhistory 1 (past ++ [(state,image)]).

Definition forward_shared_inv (N : namespace) addr slots marker γimage γhistory : iProp Σ := (* put the current image and sample history under a shared Iris invariant *)
  inv N (forward_shared_body addr slots marker γimage γhistory).

Local Lemma forward_sample_precedes_latest past state image other_state other index : (* {a history entry and forward progress from every stored sample to the current image} compare a sample with the latest image {the sample index is at most the latest index and the image advances to the current one} *)
  (past ++ [(state,image)]) !! index = Some (other_state,other) ->
  forward_samples_below past image ->
  (index <= length past)%nat ∧ forward_insert_progress other image.
Proof.
  intros Hlookup Hpast.
  split.
  - apply lookup_lt_Some in Hlookup. rewrite length_app /= in Hlookup. lia.
  - destruct (decide (index < length past)%nat) as [Hlt|Hge]. (* destruct distinguishes indices before the slot from indices in the remainder of the list *)
    + rewrite lookup_app_l in Hlookup; last exact Hlt.
      eapply (Hpast (other_state,other)). eapply list_elem_of_lookup_2. exact Hlookup.
    + rewrite lookup_app_r in Hlookup; last lia.
      destruct (index - length past)%nat; last discriminate.
      injection Hlookup as <- <-. apply forward_insert_progress_refl. (* apply uses forward_insert_progress_refl for reflexivity of progress when the image is unchanged *)
Qed.

Local Lemma forward_seen_latest γhistory first past state image : (* {an authoritative history whose latest index is at or beyond the search's first index} witness the latest sample {returns a persistent observation of the current state and image} *)
  (first <= length past)%nat ->
  mono_list_auth_own γhistory 1 (past ++ [(state,image)]) -∗
  forward_seen γhistory first state image.
Proof.
  intros Hfirst. iIntros "Hhistory". iExists (length past). iSplit; first done.
  iApply mono_list_idx_own_get. (* iApply uses mono_list_idx_own_get for a persistent witness for a particular list index *)
  { apply list_lookup_middle. reflexivity. } (* apply uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
  iApply (mono_list_lb_own_get with "Hhistory"). (* iApply uses mono_list_lb_own_get for a persistent prefix witness for the authoritative history *)
Qed.

Local Lemma forward_shared_read_access N addr slots marker γimage γhistory first before : (* {the shared reader invariant and a previous observation} open the reader accessor {provides a current sample advancing the previous one and a heap share whose return closes the invariant} *)
  forward_shared_inv N addr slots marker γimage γhistory -∗
  forward_observe γhistory first before ={⊤,⊤∖↑N}=∗
    ∃ state image,
      ⌜forward_reader_layout slots marker state image ∧ forward_insert_progress before image⌝ ∗
      forward_seen γhistory first state image ∗
      forward_mutable_share (1/2) addr slots image ∗
      (forward_mutable_share (1/2) addr slots image ={⊤∖↑N,⊤}=∗ True).
Proof.
  iIntros "#Hinv (%before_state & %index & %Hfirst & #Hbefore)".
  iInv N as ">(%state & %image & %past & %Hview & Hheap & Himage & Hhistory)" "Hclose". (* iInv exposes the current image, its heap share, and the authoritative sample history for the load *)
  destruct Hview as (Hlayout & Hpast).
  iDestruct (mono_list_auth_idx_lookup with "Hhistory Hbefore") as %Hlookup. (* iDestruct uses mono_list_auth_idx_lookup for agreement of a history witness with the authoritative list *)
  destruct (forward_sample_precedes_latest _ _ _ _ _ _ Hlookup Hpast) as [Hindex Hprogress].
  iPoseProof (forward_seen_latest γhistory first past state image ltac:(lia) with "Hhistory") as "#Hseen". (* iPoseProof uses forward_seen_latest for a persistent observation of the current history index *)
  iModIntro. iExists state, image. iFrame "Hseen Hheap".
  iSplit; first done.
  iIntros "Hheap". iMod ("Hclose" with "[Hheap Himage Hhistory]"); last done. (* iMod returns the borrowed heap share and restores the shared reader invariant *)
  iNext. iExists state, image, past. iFrame. done.
Qed.

(** the first sample records the current image before the call starts and sets the lower bound for its observations.
    Later observations come from atomic read steps *)
Definition forward_start_sample γhistory (first : nat) (state : WDFastSpec.State) (image : reader_image) : iProp Σ := (* keep the exact history entry used to mark the start of a search call *)
  mono_list_idx_own γhistory first (state,image).

Local Lemma forward_observe_start N addr slots marker γimage γhistory : (* {the shared reader invariant} sample the start image {returns the index, abstract state, and image of the current entry} *)
  forward_shared_inv N addr slots marker γimage γhistory -∗
  |={⊤}=> ∃ first state image, forward_start_sample γhistory first state image.
Proof.
  iIntros "#Hinv".
  iInv N as ">(%state & %image & %past & %Hview & Hheap & Himage & Hhistory)" "Hclose". (* iInv opens the shared node invariant to expose its current image, heap share, and authoritative history *)
  iAssert (forward_start_sample γhistory (length past) state image) as "#Hseen". (* iAssert retains a persistent witness for the current history index *)
  {
    iApply mono_list_idx_own_get. (* iApply uses mono_list_idx_own_get for a persistent witness for a particular list index *)
    { apply list_lookup_middle. reflexivity. }
    iApply (mono_list_lb_own_get with "Hhistory").
  }
  iMod ("Hclose" with "[Hheap Himage Hhistory]") as "_". (* iMod restores the invariant through its closing continuation *)
  { iNext. iExists state, image, past. iFrame. done. }
  iModIntro. iExists (length past),state,image. iExact "Hseen".
Qed.

Local Lemma forward_read_in_bounds slots marker state image index : (* {a valid forward layout and an in-bounds slice index} record lookup {the record at that index exists in the image} *)
  forward_reader_layout slots marker state image ->
  (Z.of_nat index < sint.Z slots.(slice.len))%Z ->
  exists record, image.(reader_records) !! index = Some record.
Proof.
  intros (_ & _ & _ & _ & Hlength) Hbound.
  apply (proj2 (lookup_lt_is_Some _ _)). lia. (* apply converts the index bound to existence of a record, and lia uses the known slice length *)
Qed.

Lemma forward_shared_reader_loads N addr slots marker γimage γhistory first : (* {initialized atomics, the shared reader invariant, and an immutable zero direction flag} forward reader load contracts {key, pointer, and direction reads can produce observations from the shared image} *)
  is_pkg_init New.code.sync.atomic.pkg_id.atomic -∗
  forward_shared_inv N addr slots marker γimage γhistory -∗
  addr.[ConcurrentFast.Node.t, "SearchDirFlag"] ↦□ (W64 0) -∗
  forward_reader_loads (forward_observe γhistory first) (forward_seen γhistory first) addr slots marker.
Proof.
  iIntros "#Hatomic #Hinv #Hdir".
  iSplitR; last iSplitR.
  - iIntros "!#" (before index) "%Hbound Hobs".
    iApply (wp_loadRecordPtr _ (DfracOwn (1/2)) with "Hatomic"). (* iApply uses wp_loadRecordPtr for the atomic pointer accessor, which returns the sampled value and the heap share *)
    iMod (forward_shared_read_access N addr slots marker γimage γhistory first before (* iMod opens the reader accessor at the already observed image to obtain the current sample *)
      with "Hinv Hobs") as (state image) "(%Hread & #Hseen & Hheap & Hclose)".
    destruct Hread as (Hlayout & Hprogress).
    destruct (forward_read_in_bounds _ _ _ _ _ Hlayout Hbound) as (record & Hrecord). (* destruct uses forward_read_in_bounds, which shows that an in-bounds slice index identifies a record in the image *)
    iDestruct "Hheap" as "(Hcount & Hslots)".
    iEval (unfold forward_slots_share) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hrecord with "Hslots") as "([Hkey Hptr] & Hput)". (* iDestruct uses big_sepL_lookup_acc for access to one record in the separating conjunction, with a way to rebuild it *)
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>". (* iApply uses fupd_mask_intro for the mask change required by the atomic rule, with a token to restore the mask *)
    iExists record.(ConcurrentFast.Record.Ptr'). iFrame "Hptr".
    iIntros "Hptr". iMod "Hmask" as "_".
    iDestruct ("Hput" with "[$Hkey $Hptr]") as "Hslots".
    iMod ("Hclose" with "[$Hcount $Hslots]") as "_". (* iMod returns the borrowed heap share and restores the shared reader invariant *)
    iModIntro. iExists _. iSplit; first done.
    iExists state, image. iSplit.
    { iPureIntro. split; first exact Hlayout. split; first exact Hprogress.
      by rewrite /read_right_ptr nth_error_eq_lookup Hrecord. }
    iSplit; first (iExists state; iExact "Hseen"). iModIntro. iExact "Hseen".
  - iIntros "!#" (before index) "%Hbound Hobs".
    iApply (wp_LoadUint64 _ (DfracOwn (1/2)) with "Hatomic"). (* iApply uses wp_LoadUint64 for the atomic word load, preserving the current heap share *)
    iMod (forward_shared_read_access N addr slots marker γimage γhistory first before (* iMod borrows a heap share and the current sample from the shared reader invariant *)
      with "Hinv Hobs") as (state image) "(%Hread & #Hseen & Hheap & Hclose)".
    destruct Hread as (Hlayout & Hprogress).
    destruct (forward_read_in_bounds _ _ _ _ _ Hlayout Hbound) as (record & Hrecord).
    iDestruct "Hheap" as "(Hcount & Hslots)".
    iEval (unfold forward_slots_share) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hrecord with "Hslots") as "([Hkey Hptr] & Hput)".
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>".
    iExists record.(ConcurrentFast.Record.Key'). iFrame "Hkey".
    iIntros "Hkey". iMod "Hmask" as "_".
    iDestruct ("Hput" with "[$Hkey $Hptr]") as "Hslots".
    iMod ("Hclose" with "[$Hcount $Hslots]") as "_".
    iModIntro. iExists _. iSplit; first done.
    iExists state, image. iSplit.
    { iPureIntro. split; first exact Hlayout. split; first exact Hprogress.
      by rewrite /read_key nth_error_eq_lookup Hrecord. }
    iSplit; first (iExists state; iExact "Hseen"). iModIntro. iExact "Hseen".
  - iIntros "!#" (before) "Hobs".
    iApply (wp_LoadUint64 _ DfracDiscarded with "Hatomic").
    iMod (forward_shared_read_access N addr slots marker γimage γhistory first before
      with "Hinv Hobs") as (state image) "(%Hread & #Hseen & Hheap & Hclose)".
    destruct Hread as (Hlayout & Hprogress).
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>".
    iExists (W64 0). iFrame "#". iIntros "_". iMod "Hmask" as "_".
    iMod ("Hclose" with "Hheap") as "_".
    iModIntro. iSplit; first done.
    iExists state, image. iSplit.
    { iPureIntro. split; first exact Hlayout. split; first exact Hprogress.
      destruct Hlayout as (_ & _ & _ & Hdirection & _). by rewrite Hdirection. }
    iSplit; first (iExists state; iExact "Hseen"). iModIntro. iExact "Hseen".
Qed.

Local Lemma wp_LockFreeSearch_shared_forward N addr slots marker γimage γhistory (* {the shared invariant, fixed node fields, initialized atomics, and an entry-sample continuation} LockFreeSearch {returns a pointer and nil sibling, the entry resource, and an answer witness at or after that entry} *)
    (query : w64) (Q : nat -> iProp Σ) :
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ forward_shared_inv N addr slots marker γimage γhistory ∗
      addr.[ConcurrentFast.Node.t, "Records"] ↦□ slots ∗
      addr.[ConcurrentFast.Node.t, "LeftmostPtr"] ↦□ marker ∗
      addr.[ConcurrentFast.Node.t, "SiblingPtr"] ↦□ null ∗
      addr.[ConcurrentFast.Node.t, "SearchDirFlag"] ↦□ (W64 0) ∗
      (∀ first state initial, forward_start_sample γhistory first state initial ={⊤}=∗ Q first) }}}
    @! ConcurrentFast.LockFreeSearch #addr #query
  {{{ (ptr : loc), RET (#ptr, #null);
    ∃ first, Q first ∗ forward_search_answer (forward_seen γhistory first) query ptr }}}.
Proof.
  iIntros (Φ) "(#Hatomic & #Hinv & #Hslots & #Hmarker & #Hsibling & #Hdir & Hsample) HΦ".
  iMod (forward_observe_start with "Hinv") as (first state initial) "#Hstart". (* iMod samples the current history entry to bound the search’s later observations *)
  iMod ("Hsample" $! first state initial with "Hstart") as "HQ".
  iAssert (forward_observe γhistory first initial) as "#Hobs". (* iAssert turns the exact entry sample into the first reader observation *)
  { iExists state,first. iSplit; first done. iExact "Hstart". }
  iPoseProof (forward_shared_reader_loads N addr slots marker γimage γhistory first (* iPoseProof uses forward_shared_reader_loads to derive the reader's atomic load contracts by opening the shared image invariant at the loads *)
    with "Hatomic Hinv Hdir") as "#Hreads".
  iApply (wp_LockFreeSearch_forward (forward_observe γhistory first) (forward_seen γhistory first) (* iApply uses wp_LockFreeSearch_forward to prove the generated forward search given the atomic load contracts and an initial observation *)
    addr slots marker initial query with "[$Hreads $Hslots $Hmarker $Hsibling $Hobs]").
  iNext. iIntros (latest ptr) "[_ Hanswer]".
  iApply ("HΦ" $! ptr). iExists first. iFrame "HQ Hanswer".
Qed.
End SharedForwardImage.

(** the writer retains enough ownership to evaluate store operands. The
    second share is lent to the writer at the actual atomic reduction *)
Inductive forward_shared_write := (* name the key, pointer, and count writes that a shared forward writer can perform *)
| ForwardWriteKey (index : nat) (key : w64) (* write a key to the specified record slot *)
| ForwardWritePointer (index : nat) (ptr : loc) (* write a pointer to the specified record slot *)
| ForwardIncrementCount. (* increment the node’s record count *)

Local Definition apply_forward_shared_write (before : reader_image) (write : forward_shared_write) : option reader_image := (* compute the next reader image after one shared write *)
  let records := before.(reader_records) in
  let header := before.(reader_header) in
  match write with
  | ForwardWriteKey index key =>
      option_map (fun slot => image_with_records header
        (<[index := ConcurrentFast.Record.mk key slot.(ConcurrentFast.Record.Ptr')]> records)) (records !! index)
  | ForwardWritePointer index ptr =>
      option_map (fun slot => image_with_records header
        (<[index := ConcurrentFast.Record.mk slot.(ConcurrentFast.Record.Key') ptr]> records)) (records !! index)
  | ForwardIncrementCount => Some (reader_add_count before)
  end.

Section SharedForwardStores. (* prove atomic writes that update both the heap and the sample history *)
Context `{hG : heapGS Σ, !ffi_semantics _ _, !allG Σ, !ghost_varG Σ reader_image}. (* assume a Goose heap model, external call semantics and proof-only variables for the current image *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection SharedStoreSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "SharedStoreSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition forward_shared_writer addr γimage (image : reader_image) : iProp Σ := (* give the writer read-only access to the fixed fields, half of the mutable heap, and its current image token *)
  let header := image.(reader_header) in
  let slots := header.(ConcurrentFast.Node.Records') in
  (addr.[ConcurrentFast.Node.t, "LeftmostPtr"] ↦□ header.(ConcurrentFast.Node.LeftmostPtr') ∗
   addr.[ConcurrentFast.Node.t, "SiblingPtr"] ↦□ header.(ConcurrentFast.Node.SiblingPtr') ∗
   addr.[ConcurrentFast.Node.t, "Records"] ↦□ slots ∗
   addr.[ConcurrentFast.Node.t, "Cnt"] ↦{#1/2} header.(ConcurrentFast.Node.Cnt') ∗
   addr.[ConcurrentFast.Node.t, "NodeCapacity"] ↦□ header.(ConcurrentFast.Node.NodeCapacity') ∗
   addr.[ConcurrentFast.Node.t, "SearchDirFlag"] ↦□ header.(ConcurrentFast.Node.SearchDirFlag') ∗
   forward_slots_share (1/2) slots image.(reader_records) ∗
   ghost_var γimage (1/2) image)%I.

Local Lemma forward_shared_write_access N addr slots marker γimage γhistory before : (* {the shared invariant and the writer's before-image token and heap share} open the writer accessor {full ownership is available, and committing a valid forward update records the after-image and restores the writer's shares} *)
  forward_shared_inv N addr slots marker γimage γhistory -∗
  ghost_var γimage (1/2) before -∗ forward_mutable_share (1/2) addr slots before
    ={⊤,⊤∖↑N}=∗
    (∃ state, ⌜forward_reader_layout slots marker state before⌝) ∗
    forward_mutable_share 1 addr slots before ∗
    (∀ state after, ⌜forward_reader_layout slots marker state after ∧
                     forward_insert_progress before after⌝ -∗
      forward_mutable_share 1 addr slots after ={⊤∖↑N,⊤}=∗
      ghost_var γimage (1/2) after ∗ forward_mutable_share (1/2) addr slots after).
Proof.
  iIntros "#Hinv Hwriter Hbefore".
  iInv N as ">(%state & %current & %past & %Hview & Hheap & Hcurrent & Hhistory)" "Hclose". (* iInv opens the shared node invariant to expose its current image, heap share, and authoritative history *)
  iDestruct (ghost_var_agree with "Hwriter Hcurrent") as %<-. (* iDestruct turns agreement of the image shares into equality of the writer’s and invariant’s before-images *)
  destruct Hview as (Hlayout & Hpast).
  iModIntro.
  iSplit; first by iExists state.
  iSplitL "Hbefore Hheap".
  { rewrite forward_mutable_half_split. iFrame. } (* rewrite exchanges full heap ownership for the two compatible image shares *)
  iIntros (state' after Hnext) "Hfull".
  destruct Hnext as (Hnext_layout & Hprogress).
  iMod (ghost_var_update_halves after with "Hwriter Hcurrent") as "(Hwriter & Hcurrent)". (* iMod updates both shares of the image token to the same after-image *)
  iMod (mono_list_auth_own_update_app [(state',after)] with "Hhistory") as "[Hhistory _]". (* iMod appends the after-image to the authoritative history while preserving old witnesses *)
  iEval (rewrite forward_mutable_half_split) in "Hfull".
  iDestruct "Hfull" as "[Hafter Hheap]".
  iMod ("Hclose" with "[Hhistory Hheap Hcurrent]") as "_". (* iMod restores the invariant through its closing continuation *)
  {
    iNext. iExists state', after, (past ++ [(state,before)]). iFrame.
    iPureIntro. split; first exact Hnext_layout.
    eapply forward_samples_advance; eauto.
  }
  by iFrame.
Qed.

Local Lemma forward_shared_write_preserves_layout before write after : (* {a modeled shared write produces an after-image} apply_forward_shared_write {the slice descriptor and record-list length are unchanged} *)
  apply_forward_shared_write before write = Some after ->
  after.(reader_header).(ConcurrentFast.Node.Records') =
    before.(reader_header).(ConcurrentFast.Node.Records') ∧
  length after.(reader_records) = length before.(reader_records).
Proof.
  destruct before as [header records], write;
    cbn [apply_forward_shared_write reader_header reader_records]; (* cbn exposes each write’s effect on the header and record list so the fixed layout can be compared *)
    try (destruct (records !! index); last discriminate);
    intros [= <-]; cbn [image_with_records reader_header reader_records
      reader_add_count]; split; try reflexivity; by rewrite length_insert.
Qed.

Local Lemma forward_shared_next_layout slots marker state state' before write after : (* {a valid starting layout and a modeled write yielding a well-formed advancing view} lift the after-image to the shared layout {the next image respects the fixed slice, marker, and direction} *)
  forward_reader_layout slots marker state before ->
  apply_forward_shared_write before write = Some after ->
  reader_view_wf state' after ->
  forward_insert_progress before after ->
  forward_reader_layout slots marker state' after.
Proof.
  intros (_ & Hslots & Hmarker & Hdirection & Hlength) Hwrite Hwf Hprogress.
  destruct (forward_shared_write_preserves_layout _ _ _ Hwrite) as [Hslots' Hlength']. (* destruct uses forward_shared_write_preserves_layout, which shows that a modeled shared write preserves the record slice descriptor and the number of slots *)
  split; first exact Hwf. split; first congruence.
  split; first by rewrite -(forward_leftmost_fixed _ _ Hprogress).
  split; last congruence.
  unfold reader_direction in *. by rewrite -(forward_direction_fixed _ _ Hprogress).
Qed.

Local Definition forward_shared_write_call addr slots write : goose_lang.expr := (* build the atomic Go call for a shared key, pointer, or count write *)
  match write with
  | ForwardWriteKey index key =>
      (@! atomic.StoreUint64
        #((slice_index_ref ConcurrentFast.Record.t (Z.of_nat index) slots).[ConcurrentFast.Record.t, "Key"]) #key)%E
  | ForwardWritePointer index ptr =>
      (@! atomic.StorePointer
        #((slice_index_ref ConcurrentFast.Record.t (Z.of_nat index) slots).[ConcurrentFast.Record.t, "Ptr"]) #ptr)%E
  | ForwardIncrementCount =>
      (@! atomic.AddInt64 #addr.[ConcurrentFast.Node.t, "Cnt"] #(W64 1))%E
  end.

Local Definition forward_shared_write_result (before : reader_image) write : goose_lang.val := (* compute the return value of a shared atomic write *)
  match write with
  | ForwardWriteKey _ _ | ForwardWritePointer _ _ => #()
  | ForwardIncrementCount => #(word.add before.(reader_header).(ConcurrentFast.Node.Cnt') (W64 1))
  end.

Local Lemma wp_forward_shared_atomic_write N addr slots marker γimage γhistory before write after state' : (* {the shared invariant and writer shares, with a modeled write to a well-formed advancing image} atomic shared write {returns the modeled result and after-image shares while recording the update} *)
  before.(reader_header).(ConcurrentFast.Node.Records') = slots ->
  apply_forward_shared_write before write = Some after ->
  reader_view_wf state' after ->
  forward_insert_progress before after ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ forward_shared_inv N addr slots marker γimage γhistory ∗
      forward_mutable_share (1/2) addr slots before ∗ ghost_var γimage (1/2) before }}}
    forward_shared_write_call addr slots write
  {{{ RET forward_shared_write_result before write;
      forward_mutable_share (1/2) addr slots after ∗ ghost_var γimage (1/2) after }}}.
Proof.
  intros Hslots Hwrite Hwf Hprogress.
  iIntros (Φ) "(#Hatomic & #Hinv & Hheap & Hwriter) HΦ".
  destruct before as [header records], write as [index new_key | index new_ptr |];
    pose proof Hwrite as Hupdate;
    cbn [apply_forward_shared_write forward_shared_write_call forward_shared_write_result reader_records reader_header] in Hwrite |- *;
    try (destruct (records !! index) as [record|] eqn:Hrecord; last discriminate).
  - wp_apply wp_StoreUint64. (* wp_apply uses wp_StoreUint64 for the atomic key store, returning ownership with the replacement value *)
    iMod (forward_shared_write_access with "Hinv Hwriter Hheap") as "((%state & %Hlayout) & Hheap & Hclose)". (* iMod joins the writer and invariant shares and obtains the continuation that records the update *)
    pose proof (forward_shared_next_layout _ _ _ _ _ _ _ Hlayout Hupdate Hwf Hprogress) as Hnext. (* pose proof uses forward_shared_next_layout to combine an update's layout facts and reader conditions to show the next image fits the shared node *)
    injection Hwrite as <-. (* injection derives equality of the arguments to the matching constructors *)
    iDestruct "Hheap" as "(Hcount & Hslots)".
    iEval (unfold forward_slots_share; cbn [reader_records]) in "Hslots".
    iDestruct (big_sepL_insert_acc _ _ _ _ Hrecord with "Hslots") as "([Hkey Hptr] & Hput)". (* iDestruct uses big_sepL_insert_acc for access to the target record and a way to rebuild ownership after replacing it *)
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>". (* iApply uses fupd_mask_intro for the mask change required by the atomic rule, with a token to restore the mask *)
    iExists record.(ConcurrentFast.Record.Key'). iFrame "Hkey".
    iIntros "Hkey". iMod "Hmask" as "_".
    iDestruct ("Hput" $! (ConcurrentFast.Record.mk new_key record.(ConcurrentFast.Record.Ptr'))
      with "[$Hkey $Hptr]") as "Hslots".
    iMod ("Hclose" $! state' (image_with_records header (* iMod closes the invariant with the modeled after-image from this atomic write *)
      (<[index := ConcurrentFast.Record.mk new_key record.(ConcurrentFast.Record.Ptr')]> records)) with "[] [Hcount Hslots]") as "[Hwriter Hheap]".
    { iPureIntro. exact (conj Hnext Hprogress). }
    { rewrite /forward_mutable_share /forward_slots_share; iFrame. }
    iModIntro. iApply "HΦ". iFrame.
  - wp_apply wp_StorePointer. (* wp_apply uses wp_StorePointer for the atomic pointer store, returning ownership with the replacement pointer *)
    iMod (forward_shared_write_access with "Hinv Hwriter Hheap") as "((%state & %Hlayout) & Hheap & Hclose)".
    pose proof (forward_shared_next_layout _ _ _ _ _ _ _ Hlayout Hupdate Hwf Hprogress) as Hnext.
    injection Hwrite as <-.
    iDestruct "Hheap" as "(Hcount & Hslots)".
    iEval (unfold forward_slots_share; cbn [reader_records]) in "Hslots".
    iDestruct (big_sepL_insert_acc _ _ _ _ Hrecord with "Hslots") as "([Hkey Hptr] & Hput)".
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>".
    iExists record.(ConcurrentFast.Record.Ptr'). iFrame "Hptr".
    iIntros "Hptr". iMod "Hmask" as "_".
    iDestruct ("Hput" $! (ConcurrentFast.Record.mk record.(ConcurrentFast.Record.Key') new_ptr)
      with "[$Hkey $Hptr]") as "Hslots".
    iMod ("Hclose" $! state' (image_with_records header
      (<[index := ConcurrentFast.Record.mk record.(ConcurrentFast.Record.Key') new_ptr]> records)) with "[] [Hcount Hslots]") as "[Hwriter Hheap]".
    { iPureIntro. exact (conj Hnext Hprogress). }
    { rewrite /forward_mutable_share /forward_slots_share; iFrame. }
    iModIntro. iApply "HΦ". iFrame.
  - wp_apply wp_AddInt64. (* wp_apply uses wp_AddInt64 for the atomic signed addition, exposing the updated value and cell ownership *)
    iMod (forward_shared_write_access with "Hinv Hwriter Hheap") as "((%state & %Hlayout) & Hheap & Hclose)".
    pose proof (forward_shared_next_layout _ _ _ _ _ _ _ Hlayout Hupdate Hwf Hprogress) as Hnext.
    injection Hwrite as <-.
    iDestruct "Hheap" as "(Hcount & Hslots)".
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>".
    iExists header.(ConcurrentFast.Node.Cnt'). iFrame "Hcount".
    iIntros "Hcount". iMod "Hmask" as "_".
    iMod ("Hclose" $! state' (reader_add_count (image_with_records header records)) with "[] [Hcount Hslots]") as "[Hwriter Hheap]".
    { iPureIntro. exact (conj Hnext Hprogress). }
    { rewrite /forward_mutable_share /forward_slots_share; iFrame. }
    iModIntro. iApply "HΦ". iFrame.
Qed.
End SharedForwardStores.

Section SharedForwardConstructor. (* initialize the shared image and writer resources from a freshly constructed node *)
Context `{hG : heapGS Σ, !ffi_semantics _ _, !allG Σ, !ghost_varG Σ reader_image}. (* assume a Goose heap model, external call semantics and proof-only variables for the current image *)
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions}. (* assume the Go and generated FAST semantics used by this section *)
Collection SharedConstructorSemantics := sem + fast_sem. (* group the Go and FAST assumptions for this section *)
Local Set Default Proof Using "SharedConstructorSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Lemma forward_own_slice_words slots (records : list ConcurrentFast.Record.t) : (* {typed ownership of the record slice and the matching image list} expand slice ownership {the writer owns the key and pointer words of the individual slots} *)
  slots ↦* records -∗ forward_slots_share 1 slots records.
Proof.
  rewrite own_slice_unseal /own_slice_def. (* rewrite exposes the owned slice representation so its record fields can be separated *)
  iIntros "[%Hempty | [Harray _]]".
  { destruct Hempty as [_ ->]. rewrite /forward_slots_share /=. done. }
  iDestruct (typed_pointsto_split with "Harray") as "[_ Hrecords]".
  rewrite /forward_slots_share /forward_record_words_share.
  iApply (big_sepL_mono with "Hrecords").
  intros index record Hlookup.
  iIntros "Hrecord". iStructNamed "Hrecord". iFrame.
Qed.

Local Lemma init_forward_shared_image N E addr slots marker state image : (* {full ownership of the mutable fields and an initial image with the fixed reader layout} initialize the shared image {creates the invariant and history and returns the writer's image resources} *)
  ↑N ⊆ E -> forward_reader_layout slots marker state image ->
  forward_mutable_share 1 addr slots image ={E}=∗
  ∃ γimage γhistory, forward_shared_inv N addr slots marker γimage γhistory ∗
    ghost_var γimage (1/2) image ∗ forward_mutable_share (1/2) addr slots image.
Proof.
  iIntros (Hmask Hlayout) "Hheap".
  iMod (ghost_var_alloc image) as (γimage) "[Hwriter Hreader]". (* iMod allocates the image token and splits it between the writer and invariant *)
  iMod (mono_list_own_alloc [(state,image)]) as (γhistory) "[Hhistory _]". (* iMod initializes the authoritative history with the first state and image *)
  iEval (rewrite forward_mutable_half_split) in "Hheap".
  iDestruct "Hheap" as "[Hwrite Hread]".
  iMod (inv_alloc N _ (forward_shared_body addr slots marker γimage γhistory) (* iMod installs the Iris invariant with the image and resources it protects *)
    with "[Hread Hreader Hhistory]") as "#Hinv".
  { iNext. iExists state,image,[]. iFrame. iPureIntro. split; first exact Hlayout. set_solver. }
  iModIntro. iExists γimage,γhistory. iFrame "Hinv Hwriter Hwrite".
Qed.

Local Lemma new_node_forward_entry addr marker slots capacity : (* {a well-formed initial reader view and a slice of the correct length} check the empty forward image {it meets the forward insert-entry conditions} *)
  reader_view_wf (empty_reader_state addr capacity) (new_node_image marker slots capacity) ->
  sint.Z slots.(slice.len) = Z.of_nat (length (new_node_image marker slots capacity).(reader_records)) ->
  forward_insert_entry addr (empty_reader_state addr capacity) (new_node_image marker slots capacity) ∧
  forward_reader_layout slots marker (empty_reader_state addr capacity) (new_node_image marker slots capacity).
Proof.
  intros Hview Hlength. split. (* split separates the constructor’s empty reader view from the remaining count and sentinel checks *)
  - unfold forward_insert_entry. cbn [empty_reader_state new_node_image reader_header reader_records
      WDFastSpec.node_addr WDFastSpec.node_valid_pairs].
    split; first reflexivity. split; first exact Hview.
    split; first reflexivity. split; first reflexivity. split; [exact Hlength|reflexivity].
  - unfold forward_reader_layout. split; first exact Hview.
    split; first reflexivity. split; first reflexivity. split; [reflexivity|exact Hlength].
Qed.

Lemma wp_NewNode_shared_forward N (capacity : w64) : (* {an admissible constructor capacity} NewNode {returns an empty shared node invariant and the resources needed by its writer} *)
  {{{ ⌜(0 < sint.Z capacity < 2^63 - 1)%Z⌝ }}}
    @! ConcurrentFast.NewNode #capacity
  {{{ addr marker slots γimage γhistory, RET #addr;
      let state := empty_reader_state addr capacity in
      let image := new_node_image marker slots capacity in
      ⌜forward_insert_entry addr state image⌝ ∗
      forward_shared_inv N addr slots marker γimage γhistory ∗
      forward_shared_writer addr γimage image ∗
      addr.[ConcurrentFast.Node.t, "Lock"] ↦ (zero_val sync.Mutex.t) }}}.
Proof.
  iIntros (Φ) "%Hcapacity HΦ".
  iApply wp_fupd. (* iApply uses wp_fupd for the update rule for allocating or changing Iris resources before the code runs *)
  iApply (wp_NewNode_reader_view with "[//]"). (* iApply uses wp_NewNode_reader_view, which shows that the generated constructor returns an image representing the empty abstract node *)
  iNext. iIntros (addr marker slots) "(%Hview & Hnode & Hslots)".
  iDestruct (own_slice_len with "Hslots") as %Hlength.
  destruct Hlength as [Hlength Hnonneg].
  assert (Hslice : sint.Z slots.(slice.len) =
    Z.of_nat (length (new_node_image marker slots capacity).(reader_records))).
  { rewrite Hlength Z2Nat.id; assumption || reflexivity. }
  destruct (new_node_forward_entry addr marker slots capacity Hview Hslice) as [Hentry Hlayout]. (* destruct uses new_node_forward_entry, which shows that the constructor's empty image meets the forward writer's insert-entry conditions *)
  iDestruct (forward_own_slice_words with "Hslots") as "Hslots". (* iDestruct uses forward_own_slice_words, which shows that expand typed ownership of the record slice into ownership of its key and pointer words *)
  iStructNamed "Hnode".
  iPersist "LeftmostPtr SiblingPtr Records NodeCapacity SearchDirFlag".
  iMod (init_forward_shared_image N ⊤ addr slots marker _ _ with "[Cnt Hslots]") (* iMod uses the update in init_forward_shared_image to obtain the resources for the next proof step *)
    as (γimage γhistory) "(#Hinv & Hwriter & Hheap)".
  { set_solver. }
  { exact Hlayout. }
  { rewrite /forward_mutable_share /new_node_image /=. iFrame. }
  iModIntro. iApply ("HΦ" $! addr marker slots γimage γhistory).
  rewrite /forward_shared_writer /forward_mutable_share /=.
  iDestruct "Hheap" as "[Hcount Hslots]". iFrame "#∗". done.
Qed.
End SharedForwardConstructor.

Section SharedInsert. (* prove the generated insert while publishing each atomic write to the shared history *)
Context `{hG : heapGS Σ, !ffi_semantics _ _, !allG Σ, (* assume a Goose heap model, external call semantics and proof-only variables for the current image and abstract state *)
  !ghost_varG Σ reader_image, !ghost_varG Σ WDFastSpec.State}.
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations and the Go mutex package used by this section *)
        {atomic_sem : atomic.Assumptions} {sync_sem : sync.Assumptions}.
Collection SharedInsertSemantics := sem + fast_sem + atomic_sem + sync_sem. (* group the Go, FAST, atomic operation and mutex assumptions for this section *)
Local Set Default Proof Using "SharedInsertSemantics". (* use the named assumptions as the default for proofs in this section *)
Context (N : namespace) (γimage γhistory : gname). (* fix the shared invariant namespace and the names of the image token and history *)

Local Definition shared_insert_image addr (image : reader_image) : iProp Σ := (* combine the writer's mutable share with the read-only fields used to identify the same node *)
  let header := image.(reader_header) in
  let slots := header.(ConcurrentFast.Node.Records') in
  (addr.[ConcurrentFast.Node.t, "LeftmostPtr"] ↦□ header.(ConcurrentFast.Node.LeftmostPtr') ∗
   addr.[ConcurrentFast.Node.t, "SiblingPtr"] ↦□ header.(ConcurrentFast.Node.SiblingPtr') ∗
   addr.[ConcurrentFast.Node.t, "Records"] ↦□ slots ∗
   addr.[ConcurrentFast.Node.t, "Cnt"] ↦{#1/2} header.(ConcurrentFast.Node.Cnt') ∗
   addr.[ConcurrentFast.Node.t, "NodeCapacity"] ↦□ header.(ConcurrentFast.Node.NodeCapacity') ∗
   addr.[ConcurrentFast.Node.t, "SearchDirFlag"] ↦□ header.(ConcurrentFast.Node.SearchDirFlag') ∗
   forward_slots_share (1/2) slots image.(reader_records) ∗
   ghost_var γimage (1/2) image ∗
   forward_shared_inv N addr slots header.(ConcurrentFast.Node.LeftmostPtr') γimage γhistory)%I.

Local Lemma wp_shared_insert_update addr before event after state' : (* {the owned shared before-image and a modeled write to a well-formed advancing after-image} shared insert update {returns the modeled result and writer ownership of the after-image} *)
  apply_forward_shared_write before event = Some after ->
  reader_view_wf state' after ->
  forward_insert_progress before after ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ shared_insert_image addr before }}}
    forward_shared_write_call addr before.(reader_header).(ConcurrentFast.Node.Records') event
  {{{ RET forward_shared_write_result before event; shared_insert_image addr after }}}.
Proof.
  intros Hupdate Hwf Hprogress.
  iIntros (Φ) "(#Hatomic & #Hleft & #Hsibling & #Hdescriptor & Hcount & #Hcapacity &
    #Hdirection & Hslots & Hwriter & #Hinvariant) HΦ".
  iApply (wp_forward_shared_atomic_write N addr _ _ γimage γhistory before event after state' (* iApply uses wp_forward_shared_atomic_write to execute a shared atomic write and update the image and history consistently with the heap *)
    eq_refl Hupdate Hwf Hprogress with "[$Hatomic $Hinvariant Hcount Hslots Hwriter]").
  { rewrite /forward_mutable_share. iFrame. }
  iNext. iIntros "([Hcount Hslots] & Hwriter)".
  iApply "HΦ".
  destruct before as [header records], event;
    cbn [apply_forward_shared_write reader_header reader_records] in Hupdate;
    try (destruct (records !! index); last discriminate);
    injection Hupdate as <-; (* injection derives equality of the arguments to the matching constructors *)
    rewrite /shared_insert_image /forward_shared_writer /image_with_records /reader_add_count /=;
    iFrame "Hcount Hslots Hwriter Hinvariant Hleft Hsibling Hdescriptor Hcapacity Hdirection".
Qed.

Local Lemma wp_shared_insert_key addr state header prefix suffix (old new : w64) ptr : (* {an owned shared image and a key replacement giving a valid advancing view} shared key write {updates the key and records the resulting reader image} *)
  let before := image_at_slot header prefix old ptr suffix in
  let after := image_at_slot header prefix new ptr suffix in
  reader_view_wf state after -> forward_insert_progress before after ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ shared_insert_image addr before }}}
    @! atomic.StoreUint64 #((slice_index_ref ConcurrentFast.Record.t (Z.of_nat (length prefix))
      header.(ConcurrentFast.Node.Records')).[ConcurrentFast.Record.t, "Key"]) #new
  {{{ RET #(); shared_insert_image addr after }}}.
Proof.
  intros before after Hwf Hprogress.
  iIntros (Φ) "Hpre HΦ".
  iApply (wp_shared_insert_update addr before (ForwardWriteKey (length prefix) new) after state (* iApply uses wp_shared_insert_update for the atomic heap update together with publication of its after-image to the history *)
    with "Hpre HΦ"); [|exact Hwf|exact Hprogress].
  unfold before, after, apply_forward_shared_write, image_at_slot, image_with_records.
  cbn [reader_header reader_records]. rewrite list_lookup_middle; last reflexivity. (* rewrite uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
  cbn [option_map].
  rewrite insert_app_r_alt; last lia. by rewrite Nat.sub_diag.
Qed.

Local Lemma wp_shared_insert_ptr addr state header prefix suffix (key : w64) old new : (* {an owned shared image and a pointer replacement giving a valid advancing view} shared pointer write {updates the pointer and records the resulting reader image} *)
  let before := image_at_slot header prefix key old suffix in
  let after := image_at_slot header prefix key new suffix in
  reader_view_wf state after -> forward_insert_progress before after ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ shared_insert_image addr before }}}
    @! atomic.StorePointer #((slice_index_ref ConcurrentFast.Record.t (Z.of_nat (length prefix))
      header.(ConcurrentFast.Node.Records')).[ConcurrentFast.Record.t, "Ptr"]) #new
  {{{ RET #(); shared_insert_image addr after }}}.
Proof.
  intros before after Hwf Hprogress.
  iIntros (Φ) "Hpre HΦ".
  iApply (wp_shared_insert_update addr before (ForwardWritePointer (length prefix) new) after state (* iApply uses wp_shared_insert_update for the atomic heap update together with publication of its after-image to the history *)
    with "Hpre HΦ"); [|exact Hwf|exact Hprogress].
  unfold before, after, apply_forward_shared_write, image_at_slot, image_with_records.
  cbn [reader_header reader_records]. rewrite list_lookup_middle; last reflexivity. (* rewrite uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
  cbn [option_map].
  rewrite insert_app_r_alt; last lia. by rewrite Nat.sub_diag.
Qed.

Local Lemma wp_shared_writeInsertKeyAndMask addr state header prefix suffix old written oldptr predecessor : (* {an owned shared record whose key and mask writes each yield a valid advancing image} writeInsertKeyAndMask under the shared invariant {records both write images and returns the final shared image resources} *)
  let before := image_at_slot header prefix old oldptr suffix in
  let middle := if decide (oldptr = null) then image_at_slot header prefix written oldptr suffix
    else image_at_slot header prefix old predecessor suffix in
  let after := image_at_slot header prefix written predecessor suffix in
  reader_view_wf state middle -> forward_insert_progress before middle ->
  reader_view_wf state after -> forward_insert_progress middle after ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ shared_insert_image addr before }}}
    @! ConcurrentFast.writeInsertKeyAndMask
      #(slice_index_ref ConcurrentFast.Record.t (Z.of_nat (length prefix)) header.(ConcurrentFast.Node.Records'))
      #predecessor #written
  {{{ RET #(); shared_insert_image addr after }}}.
Proof.
  intros before middle after Hmid Hfirst Hafter Hsecond.
  iIntros (Φ) "(#Hatomic & Himage) HΦ".
  wp_func_call. wp_call.
  iDestruct "Himage" as "(#Hleft & #Hsibling & #Hdescriptor & Hcount &
    #Hcapacity & #Hdirection & Hslots & Hwriter & #Hinvariant)".
  assert (Hlookup : (prefix ++ ConcurrentFast.Record.mk old oldptr :: suffix) !! length prefix =
    Some (ConcurrentFast.Record.mk old oldptr)) by (apply list_lookup_middle; reflexivity).
  iEval (unfold forward_slots_share, before; cbn [image_at_slot image_with_records reader_records reader_header]) in "Hslots".
  iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([Hkey Hptr] & Hput)". (* iDestruct uses big_sepL_lookup_acc for access to one record in the separating conjunction, with a way to rebuild it *)
  wp_auto.
  iDestruct ("Hput" with "[$Hkey $Hptr]") as "Hslots".
  iAssert (shared_insert_image addr before) with "[Hcount Hslots Hwriter]" as "Himage". (* iAssert packages the writer’s resources for the current shared image *)
  { rewrite /shared_insert_image /forward_shared_writer /before /= /forward_slots_share.
    iFrame "Hcount Hslots Hwriter Hinvariant Hleft Hsibling Hdescriptor Hcapacity Hdirection". }
  case_bool_decide as Hnil. (* case_bool_decide splits the nil and non-nil pointer cases *)
  - assert (Hmiddle : middle = image_at_slot header prefix written oldptr suffix).
    { unfold middle. rewrite decide_True; [reflexivity|congruence]. }
    rewrite Hmiddle in Hmid, Hfirst, Hsecond.
    wp_auto.
    wp_apply (wp_shared_insert_key with "[$Hatomic $Himage]") as "Himage"; [exact Hmid|exact Hfirst|]. (* wp_apply uses wp_shared_insert_key for the shared key write and its new history sample *)
    wp_apply (wp_concurrent_insert_fence with "[//]"). (* wp_apply uses wp_concurrent_insert_fence for the modeled fence step between atomic record accesses *)
    wp_apply (wp_shared_insert_ptr with "[$Hatomic $Himage]") as "Himage"; [exact Hafter|exact Hsecond|]. (* wp_apply uses wp_shared_insert_ptr for the shared pointer write and its new history sample *)
    wp_pures. iApply "HΦ". iExact "Himage".
  - assert (Hmiddle : middle = image_at_slot header prefix old predecessor suffix).
    { unfold middle. rewrite decide_False; [reflexivity|congruence]. }
    rewrite Hmiddle in Hmid, Hfirst, Hsecond.
    wp_auto.
    wp_apply (wp_shared_insert_ptr with "[$Hatomic $Himage]") as "Himage"; [exact Hmid|exact Hfirst|].
    wp_apply (wp_concurrent_insert_fence with "[//]").
    wp_apply (wp_shared_insert_key with "[$Hatomic $Himage]") as "Himage"; [exact Hafter|exact Hsecond|].
    wp_pures. iApply "HΦ". iExact "Himage".
Qed.
Local Lemma wp_FASTInsert_shared_prepare_operands site node_param index_param key_param addr header records (* {valid helper operands, owned locals, and the writer's shared image} evaluate shared preparation operands {reaches the resolved helper call with the specified operands and owned resources} *)
    index (i key : w64) dst_index predecessor written_key (Φ : goose_lang.val -> iProp Σ) :
  forward_prepare_bounds site header index i ->
  forward_prepare_values site header records index key = Some (dst_index, predecessor, written_key) ->
  let locals := forward_prepare_locals site node_param index_param key_param addr i key in
  let image := image_with_records header records in
  locals ∗ shared_insert_image addr image -∗
  (locals ∗ shared_insert_image addr image -∗
    WP @! ConcurrentFast.writeInsertKeyAndMask
      #(slice_index_ref ConcurrentFast.Record.t (Z.of_nat dst_index) header.(ConcurrentFast.Node.Records'))
      #predecessor #written_key {{ Φ }}) -∗
  WP forward_prepare_expr site node_param index_param key_param {{ Φ }}.
Proof.
  intros Hbounds Hvalues locals image.
  assert (Hzero : sint.Z (W64 0) = 0%Z) by reflexivity.
  iIntros "(Hlocals & Himage) Hwrite".
  destruct site; (* destruct specializes the operands and safety conditions to each generated store site *)
    cbn [forward_prepare_bounds forward_prepare_values] in Hbounds, Hvalues;
    rewrite /forward_prepare_expr /forward_prepare_code /=;
    iDestruct "Hlocals" as "(Hnode & Hlocals)";
    iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots & Hwriter & Hinvstore)".
  - destruct Hbounds as (Hindex & Hnext & Hlen).
    destruct (records !! index) as [record|] eqn:Hlookup; last discriminate. (* destruct separates the record returned by lookup from the missing-index case *)
    injection Hvalues as <- <- <-. (* injection derives equality of the arguments to the matching constructors *)
    iEval (unfold forward_slots_share, image) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([Hsource_key Hsource_ptr] & Hput)". (* iDestruct uses big_sepL_lookup_acc for access to one record in the separating conjunction, with a way to rebuild it *)
    wp_auto. rewrite Hnext decide_True; last lia.
    wp_auto. rewrite Hindex decide_True; last lia.
    wp_auto.
    rewrite Hindex decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[$Hsource_key $Hsource_ptr]") as "Hslots".
    iApply "Hwrite". subst locals image. rewrite /forward_prepare_locals /shared_insert_image /=.
    by iFrame.
  - destruct Hbounds as (Hindex & Hnext & Hlen).
    destruct (records !! index) as [record|] eqn:Hlookup; last discriminate.
    injection Hvalues as <- <- <-.
    iDestruct "Hlocals" as "(Hindex & Hkey)".
    iEval (unfold forward_slots_share, image) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([Hsource_key Hsource_ptr] & Hput)".
    wp_auto. rewrite Hnext decide_True; last lia.
    wp_auto. rewrite Hindex decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[$Hsource_key $Hsource_ptr]") as "Hslots".
    iApply "Hwrite". subst locals image. rewrite /forward_prepare_locals /shared_insert_image /=.
    by iFrame.
  - injection Hvalues as <- <- <-.
    wp_auto. rewrite Hzero decide_True; last lia.
    wp_auto.
    iApply "Hwrite". subst locals image. rewrite /forward_prepare_locals /shared_insert_image /=.
    by iFrame.
Qed.

Lemma wp_FASTInsert_shared_prepare_progress site node_param index_param key_param addr (* {valid operands, a shared loop-head image, and the key ordering bounds} prepare a shared slot {returns the prepared image and records progress after each write while the old state remains visible} *)
    old header original prefix shifted sentinel next unused index (i key written_key : w64) :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original prefix shifted sentinel next unused key i ->
  forward_prepare_bounds site header index i ->
  let before := image_with_records header (forward_loop_records prefix shifted sentinel next unused) in
  let predecessor := fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr') in
  let middle := forward_prepare_intermediate header prefix shifted sentinel next unused written_key in
  let after := forward_prepared_image header prefix shifted next unused written_key in
  forward_prepare_values site header before.(reader_records) index key =
    Some (length prefix, predecessor, written_key) ->
  (forall j other, (j < length prefix)%nat -> read_key before j = Some other ->
    (uint.Z other <= uint.Z written_key)%Z) ->
  ((hd sentinel shifted).(ConcurrentFast.Record.Ptr') ≠ null ->
    (uint.Z written_key <= uint.Z (hd sentinel shifted).(ConcurrentFast.Record.Key'))%Z) ->
  let locals := forward_prepare_locals site node_param index_param key_param addr i key in
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ locals ∗ shared_insert_image addr before }}}
    forward_prepare_expr site node_param index_param key_param
  {{{ RET #(); locals ∗ shared_insert_image addr after ∗
      ⌜(reader_view_wf old middle /\ forward_insert_progress before middle) /\
        (reader_view_wf old after /\ forward_insert_progress middle after)⌝ }}}.
Proof.
  intros Hready Hhead Hbounds before predecessor middle after Hvalues Hlower Hupper locals.
  assert (Hphase : (reader_view_wf old middle /\ forward_insert_progress before middle) /\
                   (reader_view_wf old after /\ forward_insert_progress middle after)).
  {
    pose proof (forward_prepare_slot _ _ _ _ _ _ _ _ _ _ written_key Hready Hhead) as Hprogress. (* pose proof uses forward_prepare_slot to show that both writes used to prepare the destination preserve the old reader view and advance the image *)
    subst before middle after. unfold forward_loop_records, forward_prepare_intermediate, forward_prepared_image.
    unfold forward_loop_records in Hlower.
    destruct (hd sentinel shifted). cbn zeta in Hprogress.
    exact (Hprogress Hlower Hupper).
  }
  iIntros (Φ) "(#Hatomic & Hlocals & Himage) HΦ".
  unfold before, forward_loop_records.
  iEval (unfold before, forward_loop_records) in "Himage".
  unfold before, forward_loop_records in Hvalues, Hphase.
  destruct (hd sentinel shifted) as [old_key old_ptr] eqn:Hdst.
  assert (Hmiddle : middle = if decide (old_ptr = null) then
      image_at_slot header prefix written_key old_ptr (shifted ++ next :: unused)
    else image_at_slot header prefix old_key predecessor (shifted ++ next :: unused)).
  { unfold middle, forward_prepare_intermediate, forward_prepared_image, predecessor.
    rewrite Hdst. cbn [ConcurrentFast.Record.Key' ConcurrentFast.Record.Ptr'].
    destruct (decide (old_ptr = null)) as [-> | Hnonnull]; reflexivity. } (* destruct separates the nil and non-nil pointer cases *)
  destruct Hphase as [[Hmid Hfirst] [Hafter Hsecond]].
  iApply (wp_FASTInsert_shared_prepare_operands with "[$Hlocals $Himage]"); (* iApply uses wp_FASTInsert_shared_prepare_operands to evaluate the operands of the generated preparation call while retaining the writer's shared-image resources *)
    [exact Hbounds | exact Hvalues |].
  iIntros "[Hlocals Himage]".
  iApply (wp_shared_writeInsertKeyAndMask addr old header prefix (shifted ++ next :: unused) (* iApply uses wp_shared_writeInsertKeyAndMask to execute the key and mask writes separately, recording the reader image after each atomic store *)
    old_key written_key old_ptr predecessor with "[$Hatomic $Himage]").
  - rewrite <- Hmiddle. exact Hmid.
  - rewrite <- Hmiddle. exact Hfirst.
  - exact Hafter.
  - rewrite <- Hmiddle. exact Hsecond.
  - iNext. iIntros "Himage". iApply "HΦ". iFrame "Hlocals Himage". done.
Qed.

Lemma wp_FASTInsert_shared_prepare_loop shift node_param index_param key_param addr (* {owned shared loop-head image at a found position} prepare the shared in-loop destination {records both writes and preserves the old reader view and forward progress} *)
    old header original prefix source shifted sentinel next unused (i key : w64) :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ->
  (if shift : bool then (uint.Z key < uint.Z source.(ConcurrentFast.Record.Key'))%Z
   else (uint.Z source.(ConcurrentFast.Record.Key') <= uint.Z key)%Z) ->
  let site := if shift then ForwardShift else ForwardInsertAfter in
  let written_key := if shift then source.(ConcurrentFast.Record.Key') else key in
  let before := image_with_records header (forward_loop_records (prefix ++ [source]) shifted sentinel next unused) in
  let middle := forward_prepare_intermediate header (prefix ++ [source]) shifted sentinel next unused written_key in
  let after := forward_prepared_image header (prefix ++ [source]) shifted next unused written_key in
  let locals := forward_prepare_locals site node_param index_param key_param addr i key in
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ locals ∗ shared_insert_image addr before }}}
    forward_prepare_expr site node_param index_param key_param
  {{{ RET #(); locals ∗ shared_insert_image addr after ∗
      ⌜(reader_view_wf old middle /\ forward_insert_progress before middle) /\
        (reader_view_wf old after /\ forward_insert_progress middle after)⌝ }}}.
Proof.
  intros Hready Hhead Hbranch site written_key before middle after locals.
  destruct (forward_loop_source _ _ _ _ _ _ _ _ _ _ _ Hready Hhead)
    as (Hsource & Hlookup & Hi & Hnext & Hlen).
  assert (Hbounds : forward_prepare_bounds site header (length prefix) i).
  { subst site. destruct shift; simpl; auto. }
  assert (Hvalue : forward_prepare_values site header before.(reader_records) (length prefix) key =
    Some (length (prefix ++ [source]),
      fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
        (map durability_record (prefix ++ [source])) header.(ConcurrentFast.Node.LeftmostPtr'),
      written_key)).
  {
    rewrite forward_predecessor_last length_app /= Nat.add_1_r.
    subst site written_key before. destruct shift; cbn [forward_prepare_values image_with_records reader_records];
      by rewrite Hlookup.
  }
  assert (Hbefore_image : before = image_at_slot header (prefix ++ [source])
    (hd sentinel shifted).(ConcurrentFast.Record.Key') (hd sentinel shifted).(ConcurrentFast.Record.Ptr')
    (shifted ++ next :: unused)).
  { subst before. unfold forward_loop_records, image_at_slot. by destruct (hd sentinel shifted). }
  pose proof (proj2 Hhead) as Hview. change (reader_view_wf old before) in Hview.
  rewrite Hbefore_image in Hview.
  assert (Hlower : forall index other, (index < length (prefix ++ [source]))%nat ->
    read_key before index = Some other -> (uint.Z other <= uint.Z written_key)%Z).
  {
    rewrite Hbefore_image.
    eapply (forward_keys_below_source old header prefix source (hd sentinel shifted)); [exact Hview | exact Hsource |]. (* eapply uses forward_keys_below_source, which shows that if the source key is at most the proposed write key, all keys through the source are at most that write key *)
    subst written_key. destruct shift; [lia |exact Hbranch].
  }
  assert (Hnil : sentinel.(ConcurrentFast.Record.Ptr') = null).
  { exact (proj1 (proj2 (proj2 (proj2 (proj2 Hready))))). }
  assert (Hupper : (hd sentinel shifted).(ConcurrentFast.Record.Ptr') ≠ null ->
    (uint.Z written_key <= uint.Z (hd sentinel shifted).(ConcurrentFast.Record.Key'))%Z).
  {
    subst written_key. destruct shift.
    - eapply (forward_shift_key_below_destination old header prefix source (hd sentinel shifted)); (* eapply uses forward_shift_key_below_destination, which shows that the source key copied during a shift is no greater than the key at an occupied destination *)
        [exact Hview | exact Hsource].
    - intros Hdst. exact (forward_loop_insertion_key_below_destination _ _ _ _ _ _ _ _ _ _ Hhead Hdst Hnil).
  }
  exact (wp_FASTInsert_shared_prepare_progress site node_param index_param key_param addr old header original
    (prefix ++ [source]) shifted sentinel next unused (length prefix) i key written_key
    Hready Hhead Hbounds Hvalue Hlower Hupper).
Qed.

Lemma wp_FASTInsert_shared_prepare_front node_param key_param addr (* {owned shared loop-head image at the front} prepare the shared front slot {records the masked-key preparation while preserving the old reader view} *)
    old header original sentinel next unused (i key : w64) :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original [] original sentinel next unused key i ->
  let before := image_with_records header (forward_loop_records [] original sentinel next unused) in
  let middle := forward_prepare_intermediate header [] original sentinel next unused key in
  let after := forward_prepared_image header [] original next unused key in
  let locals := forward_prepare_locals ForwardInsertFront node_param null key_param addr i key in
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ locals ∗ shared_insert_image addr before }}}
    forward_prepare_expr ForwardInsertFront node_param null key_param
  {{{ RET #(); locals ∗ shared_insert_image addr after ∗
      ⌜(reader_view_wf old middle /\ forward_insert_progress before middle) /\
        (reader_view_wf old after /\ forward_insert_progress middle after)⌝ }}}.
Proof.
  intros Hready Hhead before middle after locals.
  pose proof (proj2 Hhead) as Hview.
  pose proof Hready as (Hrep & Hroom & _ & _ & Hnil & _ & _ & _ & _ & Hslice).
  assert (Hbounds : forward_prepare_bounds ForwardInsertFront header 0 i).
  { unfold forward_prepare_bounds. rewrite Hslice. rewrite length_app /=. lia. }
  eapply wp_FASTInsert_shared_prepare_progress; [exact Hready | exact Hhead | exact Hbounds | (* eapply uses wp_FASTInsert_shared_prepare_progress to prepare a slot and publish both intermediate images while preserving the old reader view *)
    reflexivity | simpl; lia |].
  intros Hdst. exact (forward_loop_insertion_key_below_destination _ _ _ _ _ _ _ _ _ _ Hhead Hdst Hnil).
Qed.

Lemma wp_FASTInsert_shared_publish_progress front node_param index_param ptr_param addr (* {a masked shared slot and valid publication operands for a legal successful insert} publish the pointer through the shared invariant {records the new image and makes the new abstract contents visible} *)
    old new header prefix suffix sentinel unused (i key : w64) ptr :
  let predecessor := fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr') in
  let tail := suffix ++ sentinel :: unused in
  let before := image_at_slot header prefix key predecessor tail in
  let after := image_at_slot header prefix key ptr tail in
  reader_view_wf old before ->
  predecessor ≠ null ->
  WDFastSpec.state_wf new ->
  new.(WDFastSpec.node_capacity) = old.(WDFastSpec.node_capacity) ->
  new.(WDFastSpec.node_valid_pairs) =
    map (fun record => (record.(ConcurrentFast.Record.Key'), record.(ConcurrentFast.Record.Ptr')))
      (prefix ++ ConcurrentFast.Record.mk key ptr :: suffix) ->
  sentinel.(ConcurrentFast.Record.Ptr') = null -> ptr ≠ null ->
  ~ In null (map DurabilityFast.Record.Ptr' (map durability_record (prefix ++ suffix))) ->
  NoDup (header.(ConcurrentFast.Node.LeftmostPtr') ::
    map DurabilityFast.Record.Ptr' (map durability_record (prefix ++ suffix))) ->
  ptr ∉ (header.(ConcurrentFast.Node.LeftmostPtr') ::
    map DurabilityFast.Record.Ptr' (map durability_record (prefix ++ suffix))) ->
  (if front : bool then length prefix = O
    else sint.Z (word.add i (W64 1)) = Z.of_nat (length prefix)) ->
  (Z.of_nat (length prefix) < sint.Z header.(ConcurrentFast.Node.Records').(slice.len))%Z ->
  let locals := forward_publish_locals front node_param index_param ptr_param addr ptr i in
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ locals ∗ shared_insert_image addr before }}}
    forward_publish_expr front node_param index_param ptr_param
  {{{ RET #(); locals ∗ shared_insert_image addr after ∗
      ⌜reader_view_wf new after /\ forward_insert_progress before after⌝ }}}.
Proof.
  intros predecessor tail before after Hview Hpred Hwf Hcap Hcontents Hnil Hptr Hnonnull Hnodup
    Hfresh Hindex Hbound locals.
  pose proof (reader_view_publish_insert _ _ _ _ _ _ _ _ _ (* pose proof uses reader_view_publish_insert, which shows that replacing the mask with the new pointer publishes the binding and produces the legal next reader view *)
    Hview Hpred Hwf Hcap Hcontents Hnil Hptr Hnonnull Hnodup Hfresh) as Hprogress.
  destruct Hprogress as [Hafter Hprogress].
  iIntros (Φ) "(#Hatomic & (Hnode & Hptr & Hindex) & Himage) HΦ".
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity &
    Hdirection & Hslots & Hwriter & Hinvstore)".
  assert (Hzero : sint.Z (W64 0) = 0%Z) by reflexivity.
  assert (Hresolve :
      (if front then sint.Z (W64 0) else sint.Z (word.add i (W64 1))) =
      Z.of_nat (length prefix)) by (destruct front; simpl in Hindex; [rewrite Hzero Hindex; reflexivity |exact Hindex]).
  destruct front;
    rewrite /forward_publish_expr /forward_publish_code /=;
    wp_auto; rewrite Hresolve decide_True; try lia;
    try wp_auto;
    iAssert (shared_insert_image addr before) with (* iAssert packages the writer’s resources for the current shared image *)
      "[Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots Hwriter Hinvstore]" as "Himage";
    [rewrite /shared_insert_image /before /=; iFrame| | rewrite /shared_insert_image /before /=; iFrame|];
    iApply (wp_shared_insert_ptr addr new header prefix tail key predecessor ptr Hafter Hprogress (* iApply uses wp_shared_insert_ptr for the shared pointer write and its new history sample *)
      with "[$Hatomic $Himage]");
    iNext; iIntros "Himage"; iApply "HΦ"; iFrame; done.
Qed.

Lemma wp_FASTInsert_shared_forward_count node_param addr state image : (* {an owned well-formed shared image after publication} generated count increment {returns the updated count, records the new image, and preserves the reader view and forward progress} *)
  reader_view_wf state image ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ node_param ↦ addr ∗ shared_insert_image addr image }}}
    forward_count_expr node_param
  {{{ RET #(word.add image.(reader_header).(ConcurrentFast.Node.Cnt') (W64 1));
      node_param ↦ addr ∗ shared_insert_image addr (reader_add_count image) ∗
      ⌜reader_view_wf state (reader_add_count image) /\ forward_insert_progress image (reader_add_count image)⌝ }}}.
Proof.
  intros Hview.
  pose proof (reader_view_count_store _ _ Hview) as [Hafter Hprogress]. (* pose proof uses reader_view_count_store, which shows that changing only the count preserves the reader view and satisfies forward progress *)
  iIntros (Φ) "(#Hatomic & Hnode & Himage) HΦ".
  rewrite /forward_count_expr /forward_count_code /=.
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity &
    Hdirection & Hslots & Hwriter & Hinvstore)".
  wp_auto.
  iAssert (shared_insert_image addr image) with (* iAssert packages the writer’s resources for the current shared image *)
    "[Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots Hwriter Hinvstore]" as "Himage".
  { rewrite /shared_insert_image. iFrame. }
  iApply (wp_shared_insert_update addr image ForwardIncrementCount (reader_add_count image) state (* iApply uses wp_shared_insert_update for the atomic heap update together with publication of its after-image to the history *)
    eq_refl Hafter Hprogress with "[$Hatomic $Himage]").
  iNext. iIntros "Himage". iApply "HΦ". iFrame. done.
Qed.


Local Definition shared_forward_mutex_body addr marker (R : WDFastSpec.State -> iProp Σ) : iProp Σ := (* the writer mutex protects the shared-image resources and a resource for the current abstract state *)
  ∃ state image,
    ⌜forward_insert_entry addr state image ∧ image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') = marker⌝ ∗
    shared_insert_image addr image ∗ R state.

Local Definition shared_forward_mutex addr marker (R : WDFastSpec.State -> iProp Σ) : iProp Σ := (* connect the Go mutex to the shared writer resources it protects *)
  is_Mutex addr.[ConcurrentFast.Node.t, "Lock"] (shared_forward_mutex_body addr marker R).

Lemma wp_FASTInsert_shared_forward_success_exit node_param addr marker (R : WDFastSpec.State -> iProp Σ) state image : (* {the held shared mutex and the published image with a count one short} generated shared success exit {updates the count, returns the clean writer resources to the mutex, and returns true} *)
  state.(WDFastSpec.node_addr) = addr ->
  image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') = marker ->
  reader_view_wf state image ->
  sint.Z (word.add image.(reader_header).(ConcurrentFast.Node.Cnt') (W64 1)) =
    Z.of_nat (length state.(WDFastSpec.node_valid_pairs)) ->
  read_right_ptr image (length state.(WDFastSpec.node_valid_pairs)) = Some null ->
  sint.Z image.(reader_header).(ConcurrentFast.Node.Records').(slice.len) =
    Z.of_nat (length image.(reader_records)) ->
  image.(reader_header).(ConcurrentFast.Node.SearchDirFlag') = W64 0 ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗
      shared_forward_mutex addr marker R ∗ own_Mutex addr.[ConcurrentFast.Node.t, "Lock"] ∗ R state ∗
      node_param ↦ addr ∗ shared_insert_image addr image }}}
    forward_success_exit_expr node_param
  {{{ RET #true; ⌜forward_insert_entry addr state (reader_add_count image) /\
                  forward_insert_progress image (reader_add_count image)⌝ }}}.
Proof.
  intros Haddr Hmarker Hview Hsize Hnil Hslice Hdir.
  iIntros (Φ) "(#Hatomic & #Hsync & #Hmutex & Hlocked & HR & Hnode & Himage) HΦ".
  rewrite /forward_success_exit_expr /forward_success_exit_code /=.
  wp_bind (forward_count_expr node_param). (* wp_bind isolates the final count update so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_shared_forward_count _ _ _ _ Hview with "[$Hatomic $Hnode $Himage]"). (* iApply uses wp_FASTInsert_shared_forward_count to record the generated count update in the shared history while preserving the reader view *)
  iNext. iIntros "(Hnode & Himage & %Hupdate)".
  destruct Hupdate as (Hview' & Hprogress).
  assert (Hentry : forward_insert_entry addr state (reader_add_count image)).
  { exact (conj Haddr (conj Hview' (conj Hsize (conj Hnil (conj Hslice Hdir))))). }
  wp_pures. wp_auto.
  iEval (unfold shared_forward_mutex) in "Hmutex".
  wp_apply (wp_Mutex__Unlock with "[$Hsync $Hmutex $Hlocked Himage HR]") --no-auto. (* wp_apply uses wp_Mutex__Unlock for mutex release, returning the protected resources to the mutex *)
  { iExists state, (reader_add_count image). iFrame.
    iPureIntro. exact (conj Hentry Hmarker). }
  wp_pures. iApply "HΦ". done.
Qed.

Lemma wp_FASTInsert_shared_forward_shift node_param index_param addr (* {an owned shared loop-head image whose source key is larger than the insertion key} generated shared shift {records the shift writes and supplies the next loop-head layout while representing the old state} *)
    old header original prefix source shifted sentinel next unused (key i : w64) :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ->
  (uint.Z key < uint.Z source.(ConcurrentFast.Record.Key'))%Z ->
  let before := image_with_records header (forward_loop_records (prefix ++ [source]) shifted sentinel next unused) in
  let after := image_with_records header (forward_loop_records prefix (source :: shifted) sentinel next unused) in
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ node_param ↦ addr ∗ index_param ↦ i ∗
      shared_insert_image addr before }}}
    forward_shift_expr node_param index_param
  {{{ RET execute_val; node_param ↦ addr ∗ index_param ↦ i ∗ shared_insert_image addr after ∗
      ⌜forward_loop_head old header original prefix (source :: shifted) sentinel next unused key
        (word.sub i (W64 1)) /\ forward_insert_progress before after⌝ }}}.
Proof.
  intros Hready Hhead Hshift before after.
  destruct (forward_loop_source _ _ _ _ _ _ _ _ _ _ _ Hready Hhead)
    as (Hsource & Hlookup & Hi & Hnext & Hlen).
  iIntros (Φ) "(#Hatomic & Hnode & Hindex & Himage) HΦ".
  rewrite /forward_shift_expr /forward_shift_code /=.
  wp_bind (forward_prepare_expr ForwardShift node_param index_param null). (* wp_bind isolates the helper call preparing the shift destination so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_shared_prepare_loop true node_param index_param null addr _ _ _ _ _ _ _ _ _ _ _ (* iApply uses wp_FASTInsert_shared_prepare_loop to prepare the loop destination under the shared invariant and preserve forward progress *)
    Hready Hhead Hshift with "[$Hatomic $Hnode $Hindex $Himage]").
  iNext. iIntros "([Hnode Hindex] & Himage & %Hupdate)".
  destruct Hupdate as ((Hmiddle & Hfirst) & Hafter & Hsecond).
  assert (Hlayout : after = forward_prepared_image header (prefix ++ [source])
    shifted next unused source.(ConcurrentFast.Record.Key')).
  { subst after. rewrite /forward_prepared_image /image_at_slot /forward_loop_records
      /image_with_records forward_predecessor_last -app_assoc /=.
    by destruct source. }
  iEval (rewrite <- Hlayout) in "Himage".
  rewrite <- Hlayout in Hafter, Hsecond.
  assert (Hprogress : forward_insert_progress before after) by (* assert records progress from the current image to the next one *)
    (eapply forward_insert_progress_trans; [exact Hfirst | exact Hsecond]).
  assert (Hnew : forward_loop_head old header original prefix (source :: shifted)
    sentinel next unused key (word.sub i (W64 1))).
  {
    split; last exact Hafter.
    unfold WriteDurability.insert_loop_head.
    pose proof (proj1 Hhead) as (Hsplit & Hgreater & _ & Hrepr).
    rewrite map_app /= in Hsplit.
    split; first by rewrite Hsplit -app_assoc.
    split; first by constructor.
    split; first (rewrite length_map; word).
    rewrite <- project_forward_loop_records. exact (reader_view_represents _ _ Hafter).
  }
  wp_pures.
  wp_apply (wp_concurrent_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_concurrent_insert_fence for the modeled fence step between atomic record accesses *)
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots & Hwriter & Hinvstore)".
  wp_auto.
  wp_apply (wp_concurrent_cacheline_boundary with "[//]") as (boundary) "_" --no-auto. (* wp_apply uses wp_concurrent_cacheline_boundary for the cache-line boundary test on the record index *)
  destruct boundary.
  - wp_auto. rewrite Hnext decide_True; last lia.
    wp_pures. wp_apply (wp_concurrent_flush with "[//]") --no-auto. (* wp_apply uses wp_concurrent_flush for the modeled cache-line flush on the selected record *)
    wp_pures. iApply "HΦ". rewrite /shared_insert_image. iFrame. done.
  - wp_pures. iApply "HΦ". rewrite /shared_insert_image. iFrame. done.
Qed.

Lemma wp_FASTInsert_shared_publish_legal front node_param index_param ptr_param addr (* {an owned prepared shared slot at the legal position and a successful insert with a fresh non-marker pointer} generated shared publication {records the new binding and returns a valid advancing reader image that needs only the count update} *)
    old new header original prefix shifted sentinel next unused (key i : w64) (ptr : loc) :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original prefix shifted sentinel next unused key i ->
  (if front : bool then prefix = [] /\ shifted = original
   else exists earlier source, prefix = earlier ++ [source] /\
    (uint.Z source.(ConcurrentFast.Record.Key') <= uint.Z key)%Z) ->
  WDFastSpec.insert_step addr key ptr old true new ->
  ptr ≠ header.(ConcurrentFast.Node.LeftmostPtr') ->
  header.(ConcurrentFast.Node.SearchDirFlag') = W64 0 ->
  let before := forward_prepared_image header prefix shifted next unused key in
  let after := image_at_slot header prefix key ptr (shifted ++ next :: unused) in
  let locals := forward_publish_locals front node_param index_param ptr_param addr ptr i in
  reader_view_wf old before ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ locals ∗ shared_insert_image addr before }}}
    forward_publish_expr front node_param index_param ptr_param
  {{{ RET #(); locals ∗ shared_insert_image addr after ∗
      ⌜forward_insert_entry addr new (reader_add_count after) /\
        reader_view_wf new after /\ forward_insert_progress before after⌝ }}}.
Proof.
  intros Hready Hhead Hposition Hstep Hmarker_fresh Hdir before after locals Hbefore.
  pose proof (WDFastSpec.insert_step_preserves_state_wf _ _ _ _ _ _ Hstep) as Hwf.
  pose proof Hstep as Hlegal.
  apply WDFastSpec.insert_step_success_iff in Hlegal as (_ & Haddr & _ & Hptr & Hfresh & _ & Hnew_state). (* apply uses WDFastSpec.insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
  assert (Hcapacity : new.(WDFastSpec.node_capacity) = old.(WDFastSpec.node_capacity))
    by (rewrite Hnew_state; reflexivity).
  pose proof (WriteDurability.insert_ready_pairs _ _ _ _ _ _ Hready) as Hpairs. (* pose proof uses WriteDurability.insert_ready_pairs, which shows that the prepared image's original records are exactly the old state's valid pairs *)
  pose proof Hready as (_ & _ & _ & _ & _ & Hnil & Hnonnull & Hnodup & Hmarker & Hslicelen).
  pose proof (proj1 (proj1 Hhead)) as Hlayout.
  rewrite Hlayout in Hnonnull, Hnodup, Hpairs.
  assert (Hpred : fold_left (fun _ record => record.(DurabilityFast.Record.Ptr'))
    (map durability_record prefix) header.(ConcurrentFast.Node.LeftmostPtr') ≠ null).
  {
    pose proof (forward_predecessor_in_prefix header prefix) as Hmember. (* pose proof uses forward_predecessor_in_prefix, which shows that the destination slot's predecessor pointer comes from the header marker or its prefix *)
    intros Hzero. rewrite Hzero in Hmember.
    apply elem_of_cons in Hmember as [Hsame|Hin]; first by apply Hmarker; symmetry.
    apply Hnonnull. rewrite map_app List.in_app_iff. left. by apply list_elem_of_In.
  }
  assert (Hfresh' : ptr ∉ (header.(ConcurrentFast.Node.LeftmostPtr') ::
    map DurabilityFast.Record.Ptr' (map durability_record (prefix ++ shifted)))).
  {
    intros [Hsame|Hin]%elem_of_cons; first congruence.
    apply Hfresh.
    rewrite Hpairs map_map.
    rewrite map_app in Hin.
    apply list_elem_of_In in Hin. exact Hin.
  }
  assert (Hcontents : new.(WDFastSpec.node_valid_pairs) =
    map (fun record => (record.(ConcurrentFast.Record.Key'), record.(ConcurrentFast.Record.Ptr')))
      (prefix ++ ConcurrentFast.Record.mk key ptr :: shifted)).
  {
    destruct front.
    - destruct Hposition as [-> ->].
      rewrite (WriteDurability.insert_front_pairs _ _ _ _ _ _ _ _ _ _ _ Hready (proj1 Hhead) Hstep).
      simpl. rewrite map_map. reflexivity.
    - destruct Hposition as (earlier & source & -> & Hle).
      pose proof (proj1 Hhead) as Hproject.
      rewrite map_app /= in Hproject.
      rewrite (WriteDurability.insert_loop_publish_pairs _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hready
        Hproject Hle Hstep).
      rewrite !map_app /= !map_map. reflexivity.
  }
  assert (Hsite : if front then length prefix = O
      else sint.Z (word.add i (W64 1)) = Z.of_nat (length prefix)).
  {
    destruct front.
    - by destruct Hposition as [-> _].
    - destruct Hposition as (earlier & source & -> & Hle).
      destruct (forward_loop_source _ _ _ _ _ _ _ _ _ _ _ Hready Hhead) as (_ & _ & _ & Hnext & _). (* destruct uses forward_loop_source to derive the pointer facts for the active source record and its shifted neighbor from the loop invariant *)
      by rewrite length_app /= Nat.add_1_r.
  }
  assert (Hbound : (Z.of_nat (length prefix) < sint.Z header.(ConcurrentFast.Node.Records').(slice.len))%Z).
  {
    pose proof (WriteDurability.insert_loop_ready_bounds _ _ _ _ _ _ _ _ _ _ (* pose proof uses WriteDurability.insert_loop_ready_bounds to derive the loop index and destination bounds from the prepared layout and loop invariant *)
      Hready (proj1 Hhead)) as (_ & _ & Hlen).
    by rewrite length_map in Hlen.
  }
  iIntros (Φ) "(#Hatomic & Hlocals & Himage) HΦ".
  iApply (wp_FASTInsert_shared_publish_progress front node_param index_param ptr_param addr (* iApply uses wp_FASTInsert_shared_publish_progress to publish the new pointer through the shared invariant and make the new abstract state observable *)
    old new header prefix shifted next unused i key ptr Hbefore Hpred Hwf Hcapacity Hcontents
    Hnil Hptr ltac:(by rewrite map_app) ltac:(by rewrite map_app) Hfresh' Hsite Hbound
    with "[$Hatomic $Hlocals $Himage]").
  iNext. iIntros "(Hlocals & Himage & %Hupdate)".
  destruct Hupdate as (Hafter & Hprogress).
  pose proof (reader_view_represents _ _ Hafter) as Hrep.
  unfold reader_image_represents in Hrep. subst after.
  cbn [image_at_slot image_with_records reader_header reader_records] in Hrep.
  rewrite map_app /= map_app in Hrep.
  assert (Hpair_map : new.(WDFastSpec.node_valid_pairs) =
    map WriteDurability.record_pair (map durability_record prefix ++
      DurabilityFast.Record.mk key ptr :: map durability_record shifted)).
  { rewrite Hcontents !map_app /= !map_map. reflexivity. }
  destruct (WriteDurability.insert_published_from_layout _ _ _ _ _ _ _ _ _ _ _
    Hready Hlayout Hpair_map Hrep) as (_ & Hcount & (first_nil & Hlookup & Hfirst_nil) & _ & Hslice).
  iApply "HΦ". iFrame.
  iPureIntro. split; last by split.
  unfold forward_insert_entry.
  split; first (rewrite Hnew_state; exact (eq_sym Haddr)).
  split; first exact (proj1 (reader_view_count_store _ _ Hafter)).
  split; first exact Hcount.
  split.
  - change (option_map ConcurrentFast.Record.Ptr'
      (nth_error (prefix ++ ConcurrentFast.Record.mk key ptr :: shifted ++ next :: unused)
        (length new.(WDFastSpec.node_valid_pairs))) = Some null).
    assert (Hmap : map durability_record (prefix ++ ConcurrentFast.Record.mk key ptr :: shifted ++ next :: unused) =
      map durability_record prefix ++ DurabilityFast.Record.mk key ptr ::
        map durability_record shifted ++ durability_record next :: map durability_record unused).
    { by rewrite map_app /= map_app. }
    rewrite <- Hmap in Hlookup. rewrite nth_error_map in Hlookup.
    destruct (nth_error (prefix ++ ConcurrentFast.Record.mk key ptr :: shifted ++ next :: unused) (* destruct separates the record returned by lookup from the missing-index case *)
      (length new.(WDFastSpec.node_valid_pairs))) as [record|]; last discriminate.
    injection Hlookup as <-. exact (f_equal Some Hfirst_nil). (* injection derives equality of the arguments to the matching constructors *)
  - split; last exact Hdir.
    cbn [reader_add_count image_at_slot image_with_records reader_header reader_records durability_header
      ConcurrentFast.Node.Records' DurabilityFast.Node.Records'] in Hslice |- *.
    rewrite Hslice !length_app /= !length_app /= !length_map. reflexivity.
Qed.

Lemma wp_FASTInsert_shared_forward_loop node_param key_param ptr_param inserted_param index_param addr (* {an owned shared loop-head image and the found-branch continuation} generated shared shift loop {returns the front layout or the found-branch postcondition, with progress across the shifts} *)
    old header original sentinel next unused (key : w64) (ptr : loc)
    start prefix shifted (i : w64) (Q : iProp Σ) :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original prefix shifted sentinel next unused key i ->
  forward_insert_progress start (image_with_records header (forward_loop_records prefix shifted sentinel next unused)) ->
  is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗
  forward_loop_locals node_param key_param ptr_param inserted_param index_param addr key ptr i ∗
  shared_insert_image addr (image_with_records header (forward_loop_records prefix shifted sentinel next unused)) -∗
  □ (∀ i prefix source shifted,
    let before := image_with_records header (forward_loop_records (prefix ++ [source]) shifted sentinel next unused) in
    ⌜forward_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ∧
       (uint.Z source.(ConcurrentFast.Record.Key') <= uint.Z key)%Z ∧ forward_insert_progress start before⌝ -∗
    forward_loop_locals node_param key_param ptr_param inserted_param index_param addr key ptr i -∗
    shared_insert_image addr before -∗
    WP forward_found_expr node_param key_param ptr_param inserted_param index_param
      {{ result, ⌜result = break_val⌝ ∗ Q }}) -∗
  WP forward_for_expr node_param key_param ptr_param inserted_param index_param
    {{ result, ⌜result = execute_val⌝ ∗
      ((∃ i,
        let after := image_with_records header (forward_loop_records [] original sentinel next unused) in
        ⌜forward_loop_head old header original [] original sentinel next unused key i ∧
          forward_insert_progress start after⌝ ∗
        forward_loop_locals node_param key_param ptr_param inserted_param index_param addr key ptr i ∗
        shared_insert_image addr after) ∨ Q) }}.
Proof.
  intros Hready Hhead Hprogress.
  iIntros "(#Hatomic & (Hnode & Hkey & Hptr & Hinserted & Hindex) & Himage) #Hfound".
  iAssert (∃ (i : w64) prefix shifted, (* iAssert records the current layout, writer resources, and progress from the starting image *)
      "%Hhead" ∷ ⌜forward_loop_head old header original prefix shifted sentinel next unused key i⌝ ∗
      "%Hprogress" ∷ ⌜forward_insert_progress start
        (image_with_records header (forward_loop_records prefix shifted sentinel next unused))⌝ ∗
      "Hnode" ∷ node_param ↦ addr ∗ "Hkey" ∷ key_param ↦ key ∗ "Hptr" ∷ ptr_param ↦ ptr ∗
      "Hinserted" ∷ inserted_param ↦ false ∗ "Hindex" ∷ index_param ↦ i ∗
      "Himage" ∷ shared_insert_image addr (image_with_records header
        (forward_loop_records prefix shifted sentinel next unused)))%I with
      "[Hnode Hkey Hptr Hinserted Hindex Himage]" as "HI".
  { iExists i, prefix, shifted. rewrite /named. iFrame. done. }
  clear Hhead Hprogress.
  rewrite /forward_for_expr /forward_subst_loop /forward_for_code /=.
  wp_pures. wp_for "HI". (* wp_for uses the loop rule, establishing the body from the supplied loop invariant *)
  assert (Hzero : sint.Z (W64 0) = 0%Z) by reflexivity.
  rewrite Hzero.
  wp_if_destruct. (* wp_if_destruct verifies the two generated conditional branches under their respective tests *)
  - destruct prefix0 as [|source unshifted] using rev_ind.
    { destruct Hhead as [[_ [_ [Hi _]]] _]. simpl in Hi. exfalso. lia. }
    destruct (forward_loop_source _ _ _ _ _ _ _ _ _ _ _ Hready Hhead)
      as (Hsource & Hlookup & Hi & Hnext & Hlen).
    iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots & Hwriter & Hinvstore)".
    iEval (unfold forward_slots_share; cbn [image_with_records reader_records reader_header]) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([Hsource_key Hsource_ptr] & Hput)". (* iDestruct uses big_sepL_lookup_acc for access to one record in the separating conjunction, with a way to rebuild it *)
    wp_auto. rewrite Hi decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[$Hsource_key $Hsource_ptr]") as "Hslots".
    iAssert (shared_insert_image addr (image_with_records header (* iAssert packages the writer’s resources for the current shared image *)
      (forward_loop_records (unshifted ++ [source]) shifted0 sentinel next unused))) with
      "[Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots Hwriter Hinvstore]" as "Himage".
    { rewrite /shared_insert_image /=. iFrame. }
    case_bool_decide as Hgreater. (* case_bool_decide splits the Boolean test and introduces its corresponding fact in each branch *)
    + wp_pures.
      iApply (wp_FASTInsert_shared_forward_shift with "[$Hatomic $Hnode $Hindex $Himage]"); (* iApply uses wp_FASTInsert_shared_forward_shift to run one shared shift, recording its writes and preserving the old represented state *)
        [exact Hready | exact Hhead | exact Hgreater |].
      iNext. iIntros "(Hnode & Hindex & Himage & %Hupdate)".
      destruct Hupdate as (Hnew & Hstep).
      wp_for_post. (* wp_for_post uses the loop-post rule, returning to the next iteration with the reestablished invariant *)
      iExists (word.sub i0 (W64 1)), unshifted, (source :: shifted0).
      rewrite /named. iFrame.
      iPureIntro. split; first exact Hnew.
      eapply forward_insert_progress_trans; eauto. (* eapply uses forward_insert_progress_trans for transitivity of forward progress across successive images *)
    + wp_pures.
      iPoseProof ("Hfound" $! i0 unshifted source shifted0 with
        "[] [Hnode Hkey Hptr Hinserted Hindex] Himage") as "Hbranch".
      { iPureIntro. split; first exact Hhead. split; [lia | exact Hprogress]. }
      { rewrite /forward_loop_locals. iFrame. }
      iApply (wp_wand with "Hbranch"). (* iApply with wp_wand connects publication in the selected branch to the loop exit rule *)
      iIntros (result) "(-> & HQ)".
      iApply wp_for_post_break. iSplit; first done. by iRight. (* iApply uses wp_for_post_break for the loop-exit rule, transferring the break result to the continuation *)
  - assert (Hempty : prefix0 = []).
    { destruct Hhead as [[_ [_ [Hi _]]] _]. destruct prefix0; [reflexivity | simpl in Hi; exfalso; lia]. }
    subst prefix0.
    assert (Horiginal : original = shifted0).
    { apply durability_records_inj. exact (proj1 (proj1 Hhead)). } (* apply uses durability_records_inj, which shows that if converted record lists agree, the original concurrent record lists agree *)
    subst shifted0.
    iSplit; first done. iLeft. iExists i0. rewrite /forward_loop_locals. iFrame. done.
Qed.

Local Definition shared_forward_post_publish addr node_param (state : WDFastSpec.State) (* describe the shared image after publication and before the final count update *)
    (start : reader_image) : iProp Σ :=
  ∃ image, node_param ↦ addr ∗ shared_insert_image addr image ∗
    ⌜reader_view_wf state image /\ forward_insert_entry addr state (reader_add_count image) /\
      forward_insert_progress start image⌝.

Lemma wp_FASTInsert_shared_forward_found node_param key_param ptr_param inserted_param index_param addr (* {the shared loop-head image at a found position for a legal insert} generated shared found-position branch {publishes the binding and returns resources for the new image with its count still to be updated} *)
    old new header original prefix source shifted sentinel next unused start (key i : w64) ptr :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ->
  (uint.Z source.(ConcurrentFast.Record.Key') <= uint.Z key)%Z ->
  forward_insert_progress start
    (image_with_records header (forward_loop_records (prefix ++ [source]) shifted sentinel next unused)) ->
  WDFastSpec.insert_step addr key ptr old true new ->
  ptr ≠ header.(ConcurrentFast.Node.LeftmostPtr') ->
  header.(ConcurrentFast.Node.SearchDirFlag') = W64 0 ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗
      forward_loop_locals node_param key_param ptr_param inserted_param index_param addr key ptr i ∗
      shared_insert_image addr (image_with_records header
        (forward_loop_records (prefix ++ [source]) shifted sentinel next unused)) }}}
    forward_found_expr node_param key_param ptr_param inserted_param index_param
  {{{ RET break_val; inserted_param ↦ true ∗ shared_forward_post_publish addr node_param new start }}}.
Proof.
  intros Hready Hhead Hbranch Hstart Hlegal Hfresh Hdir.
  destruct (forward_loop_source _ _ _ _ _ _ _ _ _ _ _ Hready Hhead)
    as (_ & _ & _ & Hnext & Hlen).
  iIntros (Φ) "(#Hatomic & (Hnode & Hkey & Hptr & Hinserted & Hindex) & Himage) HΦ".
  rewrite /forward_found_expr /forward_subst_loop /forward_found_code /=.
  wp_bind (forward_prepare_expr ForwardInsertAfter node_param index_param key_param). (* wp_bind isolates the helper call preparing the slot after the current record so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_shared_prepare_loop false node_param index_param key_param addr _ _ _ _ _ _ _ _ _ _ _ (* iApply uses wp_FASTInsert_shared_prepare_loop to prepare the loop destination under the shared invariant and preserve forward progress *)
    Hready Hhead Hbranch with "[$Hatomic $Hnode $Hindex $Hkey $Himage]").
  iNext. iIntros "((Hnode & Hindex & Hkey) & Himage & %Hupdate)".
  destruct Hupdate as ((_ & Hfirst) & Hprepared & Hsecond).
  wp_pures. wp_apply (wp_concurrent_insert_fence with "[//]") --no-auto. wp_pures. (* wp_apply uses wp_concurrent_insert_fence for the modeled fence step between atomic record accesses *)
  wp_bind (forward_publish_expr false node_param index_param ptr_param). (* wp_bind isolates the publication store inside the insertion loop so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_shared_publish_legal false node_param index_param ptr_param addr old new header original (* iApply uses wp_FASTInsert_shared_publish_legal to publish a binding through the shared invariant at the position required by the abstract insert *)
    (prefix ++ [source]) shifted sentinel next unused key i ptr Hready Hhead ltac:(exists prefix, source; split; [reflexivity | exact Hbranch]) Hlegal Hfresh Hdir Hprepared
    with "[$Hatomic $Hnode $Hindex $Hptr $Himage]").
  iNext. iIntros "((Hnode & Hptr & Hindex) & Himage & %Hfinal_store)".
  destruct Hfinal_store as (Hentry & Hview & Hpublish).
  wp_pures.
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots & Hwriter & Hinvstore)".
  wp_auto. rewrite Hnext decide_True; last lia.
  wp_pures. wp_apply (wp_concurrent_flush with "[//]") --no-auto. (* wp_apply uses wp_concurrent_flush for the modeled cache-line flush on the selected record *)
  wp_auto. iApply "HΦ". iFrame "Hinserted".
  iExists (image_at_slot header (prefix ++ [source]) key ptr (shifted ++ next :: unused)).
  iFrame "Hnode". iSplitL "Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots Hwriter Hinvstore".
  { rewrite /shared_insert_image /=. iFrame. }
  iPureIntro. split; first exact Hview. split; first exact Hentry.
  eapply forward_insert_progress_trans; first exact Hstart. (* eapply uses forward_insert_progress_trans for transitivity of forward progress across successive images *)
  eapply forward_insert_progress_trans; first exact Hfirst.
  eapply forward_insert_progress_trans; [exact Hsecond | exact Hpublish].
Qed.

Lemma wp_FASTInsert_shared_forward_front node_param key_param ptr_param addr (* {the shared loop-head image at the front for a legal insert} generated shared front-insert branch {publishes the new first pair and returns the new layout before the count update} *)
    old new header original sentinel next unused start (key i : w64) ptr :
  forward_loop_ready old header original sentinel next unused ->
  forward_loop_head old header original [] original sentinel next unused key i ->
  forward_insert_progress start
    (image_with_records header (forward_loop_records [] original sentinel next unused)) ->
  WDFastSpec.insert_step addr key ptr old true new ->
  ptr ≠ header.(ConcurrentFast.Node.LeftmostPtr') ->
  header.(ConcurrentFast.Node.SearchDirFlag') = W64 0 ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗
      shared_insert_image addr (image_with_records header (forward_loop_records [] original sentinel next unused)) }}}
    forward_front_expr node_param key_param ptr_param
  {{{ RET execute_val; shared_forward_post_publish addr node_param new start }}}.
Proof.
  intros Hready Hhead Hstart Hlegal Hfresh Hdir.
  pose proof Hready as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hslice).
  assert (Hlen : (0 < sint.Z header.(ConcurrentFast.Node.Records').(slice.len))%Z).
  { rewrite Hslice length_app /=. lia. }
  iIntros (Φ) "(#Hatomic & Hnode & Hkey & Hptr & Himage) HΦ".
  rewrite /forward_front_expr /forward_subst_loop /forward_front_code /=.
  wp_bind (forward_prepare_expr ForwardInsertFront node_param null key_param). (* wp_bind isolates the helper call preparing the front slot so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_shared_prepare_front node_param key_param addr _ _ _ _ _ _ i key Hready Hhead (* iApply uses wp_FASTInsert_shared_prepare_front to prepare the first slot under the shared invariant and preserve forward progress *)
    with "[$Hatomic $Hnode $Hkey $Himage]").
  iNext. iIntros "((Hnode & Hkey) & Himage & %Hupdate)".
  destruct Hupdate as ((_ & Hfirst) & Hprepared & Hsecond).
  wp_pures. wp_apply (wp_concurrent_insert_fence with "[//]") --no-auto. wp_pures. (* wp_apply uses wp_concurrent_insert_fence for the modeled fence step between atomic record accesses *)
  wp_bind (forward_publish_expr true node_param null ptr_param). (* wp_bind isolates the publication store at the front so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_shared_publish_legal true node_param null ptr_param addr old new header original (* iApply uses wp_FASTInsert_shared_publish_legal to publish a binding through the shared invariant at the position required by the abstract insert *)
    [] original sentinel next unused key i ptr Hready Hhead ltac:(by split) Hlegal Hfresh Hdir Hprepared
    with "[$Hatomic $Hnode $Hptr $Himage]").
  iNext. iIntros "((Hnode & Hptr & _) & Himage & %Hfinal_store)".
  destruct Hfinal_store as (Hentry & Hview & Hpublish).
  wp_pures.
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots & Hwriter & Hinvstore)".
  wp_auto.
  assert (Hzero : sint.Z (W64 0) = 0%Z) by reflexivity.
  rewrite Hzero decide_True; last lia.
  wp_pures. wp_apply (wp_concurrent_flush with "[//]") --no-auto. (* wp_apply uses wp_concurrent_flush for the modeled cache-line flush on the selected record *)
  wp_pures. iApply "HΦ".
  iExists (image_at_slot header [] key ptr (original ++ next :: unused)).
  iFrame "Hnode". iSplitL "Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots Hwriter Hinvstore".
  { rewrite /shared_insert_image /=. iFrame. }
  iPureIntro. split; first exact Hview. split; first exact Hentry.
  eapply forward_insert_progress_trans; first exact Hstart. (* eapply uses forward_insert_progress_trans for transitivity of forward progress across successive images *)
  eapply forward_insert_progress_trans; first exact Hfirst.
  eapply forward_insert_progress_trans; [exact Hsecond | exact Hpublish].
Qed.

Lemma wp_FASTInsert_shared_forward_remainder node_param key_param ptr_param addr marker (* {the shared mutex is held, the image is prepared, and a successful abstract insert is allowed} generated shared insert remainder {publishes the pair, restores the clean image to the mutex, and returns true with forward progress} *)
    (R : WDFastSpec.State -> iProp Σ) old new image (key : w64) ptr :
  forward_insert_entry addr old image ->
  image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') = marker ->
  (length old.(WDFastSpec.node_valid_pairs) < old.(WDFastSpec.node_capacity))%nat ->
  WDFastSpec.insert_step addr key ptr old true new ->
  ptr ≠ image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗
      shared_forward_mutex addr marker R ∗ own_Mutex addr.[ConcurrentFast.Node.t, "Lock"] ∗ R new ∗
      node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗ shared_insert_image addr image }}}
    concurrent_insert_after_sentinel node_param key_param ptr_param
  {{{ RET #true; ⌜exists after, forward_insert_entry addr new after /\
      forward_insert_progress image after⌝ }}}.
Proof.
  destruct image as [header records].
  intros Hentry Hmarker Hroom Hstep Hfresh.
  destruct (forward_entry_loop_ready addr old header records Hentry Hroom)
    as (original & sentinel & next & unused & -> & Hready).
  set (start := image_with_records header (original ++ sentinel :: next :: unused)).
  set (i := word.sub header.(ConcurrentFast.Node.Cnt') (W64 1)).
  pose proof Hentry as (_ & Hview & _ & _ & _ & Hdir).
  assert (Hhead : forward_loop_head old header original original [] sentinel next unused key i).
  {
    split.
    - apply (WriteDurability.insert_loop_ready_at_start _ _ _ _ _ _ _ Hready). (* apply uses WriteDurability.insert_loop_ready_at_start, which shows that the loop invariant holds when scanning starts at the last original record *)
    - exact Hview.
  }
  iIntros (Φ) "(#Hatomic & #Hsync & #Hmutex & Hlocked & HR & Hnode & Hkey & Hptr & Himage) HΦ".
  rewrite /concurrent_insert_after_sentinel /concurrent_insert_after_sentinel_code /=.
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots & Hwriter & Hinvstore)".
  wp_pures. wp_alloc inserted_param as "Hinserted".
  wp_pures. wp_store.
  wp_pures. wp_alloc index_param as "Hindex".
  wp_pures. wp_load. wp_pures. wp_load. wp_pures. wp_store.
  iAssert (shared_insert_image addr start) with (* iAssert packages the writer’s resources for the current shared image *)
    "[Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots Hwriter Hinvstore]" as "Himage".
  { rewrite /shared_insert_image /start /=. iFrame. }
  do 4 wp_pure.
  wp_bind (forward_for_expr node_param key_param ptr_param inserted_param index_param). (* wp_bind isolates the generated insertion loop so the surrounding code can be handled afterward *)
  iApply (wp_wand with "[Hnode Hkey Hptr Himage Hinserted Hindex]"). (* iApply with wp_wand connects the established WP to the postcondition expected by the surrounding code *)
  {
    iApply (wp_FASTInsert_shared_forward_loop node_param key_param ptr_param inserted_param index_param (* iApply uses wp_FASTInsert_shared_forward_loop to run the shared shift loop, composing the progress of its recorded images *)
      addr old header original sentinel next unused key ptr start original [] i
      (inserted_param ↦ true ∗ shared_forward_post_publish addr node_param new start)%I
      Hready Hhead (forward_insert_progress_refl start)
      with "[$Hatomic $Himage Hnode Hkey Hptr Hinserted Hindex]").
    { rewrite /forward_loop_locals /i. iFrame. }
    iModIntro. iIntros (index prefix source shifted) "%Hcase Hlocals Himage".
    destruct Hcase as (Hloop & Hbranch & Hprogress).
    iApply (wp_FASTInsert_shared_forward_found node_param key_param ptr_param inserted_param index_param (* iApply uses wp_FASTInsert_shared_forward_found to run publication after the record found by the loop and establish the shared post-publication resources *)
      addr old new header original prefix source shifted sentinel next unused start key index ptr
      Hready Hloop Hbranch Hprogress Hstep Hfresh Hdir with "[$Hatomic $Hlocals $Himage]").
    iNext. iIntros "$". done.
  }
  iIntros (result) "(-> & Hexit)". wp_pures.
  wp_bind (if: _ then _ else _)%E. (* wp_bind isolates the next conditional, keeping its continuation separate so the surrounding code can be handled afterward *)
  set (after_front := (λ result : goose_lang.val, ⌜result = execute_val⌝ ∗
    shared_forward_post_publish addr node_param new start)%I).
  iApply (wp_wand _ _ _ after_front with "[Hexit]"). (* iApply with wp_wand gives the optional front-insert branch the postcondition required by the common exit *)
  - iDestruct "Hexit" as "[(%index & %Hcase & Hlocals & Himage) | [Hinserted Hpublished]]".
    + destruct Hcase as (Hloop & Hprogress).
      iDestruct "Hlocals" as "(Hnode & Hkey & Hptr & Hinserted & Hindex)".
      wp_pures. wp_load. wp_pures.
      iApply (wp_FASTInsert_shared_forward_front node_param key_param ptr_param addr old new header original sentinel (* iApply uses wp_FASTInsert_shared_forward_front to run front publication and establish the shared post-publication resources *)
        next unused start key index ptr Hready Hloop Hprogress Hstep Hfresh Hdir
        with "[$Hatomic $Hnode $Hkey $Hptr $Himage]").
      iNext. iIntros "$". done.
    + wp_pures. wp_load. wp_pures. subst after_front. by iFrame.
  - iIntros (result) "(-> & %published & Hnode & Himage & %Hpublished)".
    destruct Hpublished as (Hview' & Hentry' & Hprogress).
    do 3 wp_pure.
    destruct Hentry' as (Haddr & _ & Hcount & Hnil & Hslice & Hdir').
    pose proof (forward_leftmost_fixed _ _ Hprogress) as Hleft.
    change (Some header.(ConcurrentFast.Node.LeftmostPtr') =
      Some published.(reader_header).(ConcurrentFast.Node.LeftmostPtr')) in Hleft.
    injection Hleft as Hsame_marker. (* injection derives equality of the arguments to the matching constructors *)
    change (header.(ConcurrentFast.Node.LeftmostPtr') = marker) in Hmarker.
    assert (Hpublished_marker : published.(reader_header).(ConcurrentFast.Node.LeftmostPtr') = marker) by congruence.
    iApply (wp_FASTInsert_shared_forward_success_exit node_param addr marker R new published Haddr (* iApply uses wp_FASTInsert_shared_forward_success_exit to update the count, return the writer resources to the mutex, and report success *)
      Hpublished_marker Hview' Hcount Hnil Hslice Hdir'
      with "[$Hatomic $Hsync $Hmutex $Hlocked $HR $Hnode $Himage]").
    iNext. iIntros "%Hupdate". destruct Hupdate as (Hfinal & Hcount_step).
    iApply "HΦ". iPureIntro.
    exists (reader_add_count published). split; first exact Hfinal.
    eapply forward_insert_progress_trans; eauto. (* eapply uses forward_insert_progress_trans for transitivity of forward progress across successive images *)
Qed.

Lemma wp_FASTInsert_shared_forward_entry addr marker (R : WDFastSpec.State -> iProp Σ) (* {initialized packages, the shared writer mutex, and continuations for capacity cases} FASTInsert entry on a shared node {returns false if full or prepares the sentinel and supplies the locked image to the remainder} *)
    (G : iProp Σ) (key : w64) (ptr : loc) (Φ : lang.goose_lang.val -> iProp Σ) :
  is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗
    shared_forward_mutex addr marker R -∗ G -∗
  ((∀ state image, ⌜forward_insert_entry addr state image ∧
      length state.(WDFastSpec.node_valid_pairs) = state.(WDFastSpec.node_capacity)⌝ -∗
    G -∗ R state -∗ R state ∗ ▷ Φ #false) ∧
  (∀ (node_param key_param ptr_param : loc) state image,
    ⌜forward_insert_entry addr state image ∧
      image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') = marker ∧
      (length state.(WDFastSpec.node_valid_pairs) < state.(WDFastSpec.node_capacity))%nat⌝ -∗
    own_Mutex addr.[ConcurrentFast.Node.t, "Lock"] -∗ G -∗ R state -∗
    node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗ shared_insert_image addr image -∗
    WP concurrent_insert_after_sentinel node_param key_param ptr_param {{ Φ }})) -∗
  WP @! ConcurrentFast.FASTInsert #addr #key #ptr {{ Φ }}.
Proof.
  iIntros "(#Hatomic & #Hsync & #Hmutex) HG Hcases".
  wp_func_call. wp_call. wp_auto.
  iEval (unfold shared_forward_mutex) in "Hmutex".
  wp_apply (wp_Mutex__Lock with "[$Hsync $Hmutex]") as "(Hlocked & Hentry)". (* wp_apply uses wp_Mutex__Lock for mutex acquisition, obtaining the lock token and the resources it protects *)
  iDestruct "Hentry" as (state [header records]) "(%Hentry & Himage & HR)".
  destruct Hentry as ((Haddr & Hview & Hcount & Hsentinel & Hslice & Hdir) & Hmarker).
  cbn [reader_header reader_records] in Hcount, Hslice, Hdir.
  set (image := image_with_records header records).
  pose proof (reader_view_represents _ _ Hview) as Hrep.
  destruct Hrep as (Hwf & Hsibling & Hcapacity & Hlength & _).
  change (header.(ConcurrentFast.Node.SiblingPtr') = null) in Hsibling.
  change (sint.Z header.(ConcurrentFast.Node.NodeCapacity') =
    Z.of_nat state.(WDFastSpec.node_capacity)) in Hcapacity.
  rewrite length_map in Hlength. cbn [reader_records] in Hlength.
  pose proof Hwf as (_ & Hcap_bounds & Hused & _).
  iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity & Hdirection & Hslots & Hwriter & Hinvstore)".
  iEval (rewrite Hsibling) in "Hsibling".
  iEval (rewrite Hdir) in "Hdirection".
  wp_auto.
  destruct (bool_decide_reflect (* destruct turns the generated Boolean branch test into pure hypotheses for its two outcomes *)
    (sint.Z header.(ConcurrentFast.Node.Cnt') < sint.Z header.(ConcurrentFast.Node.NodeCapacity'))%Z)
    as [Hroom | Hfull_count].
  - iDestruct "Hcases" as "[_ Hloop]".
    wp_pure. wp_auto.
    set (count := length state.(WDFastSpec.node_valid_pairs)) in *.
    assert (Hroom_nat : (count < state.(WDFastSpec.node_capacity))%nat) by lia.
    assert (Hnext_word : sint.Z (word.add header.(ConcurrentFast.Node.Cnt') (W64 1)) =
      Z.of_nat (S count)) by word.
    unfold read_right_ptr in Hsentinel. cbn [reader_records] in Hsentinel.
    rewrite nth_error_eq_lookup in Hsentinel.
    destruct (records !! count) as [sentinel|] eqn:Hsource; last discriminate. (* destruct separates the record returned by lookup from the missing-index case *)
    assert (Hnil : sentinel.(ConcurrentFast.Record.Ptr') = null) by (by injection Hsentinel).
    destruct (proj2 (lookup_lt_is_Some records (S count)) ltac:(lia)) as (next & Hnext).
    assert (Hnext_nil : next.(ConcurrentFast.Record.Ptr') = null).
    {
      eapply (reader_view_nil_suffix _ _ Hview count (S count)); [lia | |].
      - unfold read_right_ptr. cbn [reader_records]. by rewrite nth_error_eq_lookup Hsource.
      - unfold read_right_ptr. cbn [reader_records]. by rewrite nth_error_eq_lookup Hnext.
    }
    assert (Hentry : forward_insert_entry addr state image).
    {
      unfold forward_insert_entry. cbn [image image_with_records reader_header reader_records].
      refine (conj Haddr (conj Hview (conj Hcount (conj _ (conj Hslice Hdir))))).
      unfold read_right_ptr. cbn [reader_records]. by rewrite nth_error_eq_lookup Hsource.
    }
    iEval (unfold forward_slots_share) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hsource with "Hslots") as "([Hsource_key Hsource_ptr] & Hput)". (* iDestruct uses big_sepL_lookup_acc for access to one record in the separating conjunction, with a way to rebuild it *)
    iEval (rewrite Hnil) in "Hsource_ptr".
    rewrite Hnext_word decide_True; last lia.
    wp_auto.
    rewrite Hcount decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[Hsource_key Hsource_ptr]") as "Hslots".
    { rewrite /forward_record_words_share Hnil. iFrame. }
    iAssert (shared_insert_image addr image) with (* iAssert packages the writer’s resources for the current shared image *)
      "[Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots Hwriter Hinvstore]" as "Himage".
    { rewrite /shared_insert_image /image /= Hsibling Hdir. iFrame. }
    assert (Hstore : apply_forward_shared_write image (ForwardWritePointer (S count) null) = Some image).
    {
      unfold apply_forward_shared_write, image. cbn [image_with_records reader_records reader_header].
      rewrite Hnext. cbn [option_map].
      replace (ConcurrentFast.Record.mk next.(ConcurrentFast.Record.Key') null) with next by
        (destruct next; simpl in *; congruence).
      by rewrite list_insert_id.
    }
    wp_apply (wp_shared_insert_update addr image (ForwardWritePointer (S count) null) image state (* wp_apply uses wp_shared_insert_update for the atomic heap update together with publication of its after-image to the history *)
      Hstore Hview (forward_insert_progress_refl image) with "[$Hatomic $Himage]") as "Himage" --no-auto.
    iDestruct "Himage" as "(Hleft & Hsibling & Hdescriptor & Hcount & Hcapacity &
      Hdirection & Hslots & Hwriter & Hinvstore)".
    wp_pures.
    wp_apply (wp_concurrent_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_concurrent_insert_fence for the modeled fence step between atomic record accesses *)
    wp_auto.
    wp_apply (wp_concurrent_cacheline_boundary with "[//]") as (boundary) "_" --no-auto. (* wp_apply uses wp_concurrent_cacheline_boundary for the cache-line boundary test on the record index *)
    wp_bind (if: #boundary then _ else _)%E. (* wp_bind isolates the conditional cache-line flush so the surrounding code can be handled afterward *)
    set (after_flush := (λ result : lang.goose_lang.val,
      ⌜result = execute_val⌝ ∗ node_ptr ↦ addr ∗
      addr.[ConcurrentFast.Node.t, "Cnt"] ↦{#1/2} header.(ConcurrentFast.Node.Cnt') ∗
      addr.[ConcurrentFast.Node.t, "Records"] ↦□ header.(ConcurrentFast.Node.Records'))%I).
    iApply (wp_wand _ _ _ after_flush with "[node Hcount Hdescriptor]"). (* iApply with wp_wand keeps the prepared node image available across the optional flush *)
    + destruct boundary.
      * wp_auto. rewrite Hnext_word decide_True; last lia.
        wp_pures. wp_apply (wp_concurrent_flush with "[//]") --no-auto. (* wp_apply uses wp_concurrent_flush for the modeled cache-line flush on the selected record *)
        wp_pures. subst after_flush. by iFrame.
      * wp_pures. subst after_flush. by iFrame.
    + iIntros (result) "(-> & Hnode & Hcount & Hdescriptor)".
      iSpecialize ("Hloop" $! node_ptr key_ptr ptr_ptr state image
        with "[] Hlocked HG HR [$Hnode $key $ptr Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots Hwriter Hinvstore]").
      { iPureIntro. exact (conj Hentry (conj Hmarker Hroom_nat)). }
      { rewrite /shared_insert_image /image /= ?Hsibling ?Hdir. iFrame. }
      do 3 wp_pure.
      iExact "Hloop".
  - iDestruct "Hcases" as "[Hfull _]".
    assert (Hentry : forward_insert_entry addr state image).
    { exact (conj Haddr (conj Hview (conj Hcount (conj Hsentinel (conj Hslice Hdir))))). }
    iDestruct ("Hfull" $! state image with "[] HG HR") as "[HR Hpost]".
    { iPureIntro. split; [exact Hentry | lia]. }
    wp_pure. wp_auto.
    wp_apply (wp_Mutex__Unlock with (* wp_apply uses wp_Mutex__Unlock for mutex release, returning the protected resources to the mutex *)
      "[$Hsync $Hmutex $Hlocked Hleft Hsibling Hdescriptor Hcount Hcapacity Hdirection Hslots Hwriter Hinvstore HR]") --no-auto.
    {
      iExists state, image. iFrame "HR". iSplit.
      - iPureIntro. exact (conj Hentry Hmarker).
      - rewrite /shared_insert_image /image /= ?Hsibling ?Hdir. iFrame.
    }
    wp_auto. iExact "Hpost".
Qed.

Definition shared_forward_state_mutex addr γ marker : iProp Σ := (* use the shared writer mutex to protect half of the proof-only abstract state token *)
  shared_forward_mutex addr marker (fun state => ghost_var γ (1/2) state).

Lemma init_shared_forward_state_mutex E addr old image : (* {owned shared entry image and an uninitialized mutex cell} initialize the shared state mutex {the mutex protects the image and half the state token, and the caller receives the other half} *)
  forward_insert_entry addr old image ->
  let marker := image.(reader_header).(ConcurrentFast.Node.LeftmostPtr') in
  addr.[ConcurrentFast.Node.t, "Lock"] ↦ (zero_val sync.Mutex.t) -∗
  shared_insert_image addr image ={E}=∗
  ∃ γ, shared_forward_state_mutex addr γ marker ∗ ghost_var γ (1/2) old.
Proof.
  intros Hentry marker.
  iIntros "Hlock Himage".
  iMod (ghost_var_alloc old) as (γ) "[Hcaller Hprotected]". (* iMod allocates the initial abstract state token and provides its two shares *)
  iMod (init_Mutex (shared_forward_mutex_body addr marker (fun state => ghost_var γ (1/2) state)) (* iMod initializes the Go mutex with the resources it will protect *)
    with "Hlock [Himage Hprotected]") as "#Hmutex".
  { iNext. iExists old, image. iFrame. done. }
  iModIntro. iExists γ. rewrite /shared_forward_state_mutex /shared_forward_mutex. iFrame "#∗".
Qed.

Lemma wp_FASTInsert_shared_forward addr γ marker old (key : w64) (ptr : loc) : (* {fresh inputs, initialized packages, a shared state mutex, and the caller's old-state share} FASTInsert on the shared state mutex {returns a legal result with the caller's state share and entry images related by forward progress} *)
  WriteDurability.insert_input_fresh old marker key ptr ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗
      shared_forward_state_mutex addr γ marker ∗ ghost_var γ (1/2) old }}}
    @! ConcurrentFast.FASTInsert #addr #key #ptr
  {{{ (ok : bool) new before after, RET #ok; ghost_var γ (1/2) new ∗
      ⌜WDFastSpec.insert_step addr key ptr old ok new ∧
        forward_insert_entry addr old before ∧ forward_insert_entry addr new after ∧
        forward_insert_progress before after⌝ }}}.
Proof.
  intros (Hkey & Hptr & Hfresh & Hmarker_fresh).
  iIntros (Φ) "(#Hatomic & #Hsync & #Hmutex & Hcaller) HΦ".
  iApply (wp_FASTInsert_shared_forward_entry addr marker (fun state => ghost_var γ (1/2) state) (* iApply uses wp_FASTInsert_shared_forward_entry, which shows that acquire the shared writer mutex, check capacity, and either return false or prepare the sentinel in the shared history *)
    (ghost_var γ (1/2) old) key ptr Φ with "[$Hatomic $Hsync $Hmutex] Hcaller").
  iSplit.
  - iIntros (state image) "%Hfull Hcaller Hprotected".
    iDestruct (ghost_var_agree with "Hcaller Hprotected") as %Hagree. subst state. (* iDestruct uses ghost_var_agree for agreement of two shares of the same proof-only variable *)
    destruct Hfull as (Hentry & Hcapacity).
    pose proof Hentry as (Haddr & Hview & _).
    pose proof (reader_view_represents _ _ Hview) as (Hwf & _).
    assert (Hstep : WDFastSpec.insert_step addr key ptr old false old). (* assert states the abstract insert step used to relate the concrete update to the logical result *)
    { apply WDFastSpec.insert_step_full_iff. intuition congruence. } (* apply uses WDFastSpec.insert_step_full_iff for the full-node rule, which identifies the unchanged abstract state *)
    iFrame "Hprotected". iNext. iApply ("HΦ" $! false old image image). iFrame "Hcaller".
    iPureIntro. intuition auto using forward_insert_progress_refl.
  - iIntros (node_param key_param ptr_param state image) "%Hstate Hlocked Hcaller Hprotected
      (Hnode & Hkey & Hptr & Himage)".
    iDestruct (ghost_var_agree with "Hcaller Hprotected") as %Hagree. subst state.
    destruct Hstate as (Hentry & Hmarker & Hroom).
    pose proof Hentry as (Haddr & Hview & _).
    pose proof (reader_view_represents _ _ Hview) as (Hwf & _).
    set (new := WDFastSpec.node_state_with_valid_pair_values old
      (WDFastSpec.insert_spec old.(WDFastSpec.node_valid_pairs) key ptr)).
    assert (Hstep : WDFastSpec.insert_step addr key ptr old true new).
    { apply WDFastSpec.insert_step_success_iff. intuition congruence. } (* apply uses WDFastSpec.insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
    assert (Hfresh_marker : ptr ≠ image.(reader_header).(ConcurrentFast.Node.LeftmostPtr')) by congruence.
    iCombine "Hcaller Hprotected" as "Hstate".
    iMod (ghost_var_update new with "Hstate") as "Hstate". (* iMod changes the proof-only state token to the abstract state after the insertion *)
    iEval (rewrite -Qp.half_half) in "Hstate".
    iDestruct (ghost_var_split with "Hstate") as "[Hcaller Hprotected]".
    iApply (wp_FASTInsert_shared_forward_remainder node_param key_param ptr_param addr marker (* iApply uses wp_FASTInsert_shared_forward_remainder, which shows that complete the successful shared insertion after sentinel preparation through the final return *)
      (fun state => ghost_var γ (1/2) state) old new image key ptr Hentry Hmarker Hroom Hstep Hfresh_marker
      with "[$Hatomic $Hsync $Hmutex $Hlocked $Hprotected $Hnode $Hkey $Hptr $Himage]").
    iNext. iIntros "%Hresult". destruct Hresult as (after & Hafter & Hprogress).
    iApply ("HΦ" $! true new image after). iFrame. done.
Qed.
End SharedInsert.

Section ForwardSearchInsert. (* state the constructor, reader, and writer contracts for the same shared forward node *)
Context `{hG : heapGS Σ, !ffi_semantics _ _, !allG Σ, (* assume a Goose heap model, external call semantics and proof-only variables for the current image and abstract state *)
  !ghost_varG Σ reader_image, !ghost_varG Σ WDFastSpec.State}.
Context {sem : go.Semantics} {fast_sem : ConcurrentFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations and the Go mutex package used by this section *)
        {atomic_sem : atomic.Assumptions} {sync_sem : sync.Assumptions}.
Collection ForwardSearchInsertSemantics := sem + fast_sem + atomic_sem + sync_sem. (* group the Go, FAST, atomic operation and mutex assumptions for this section *)
Local Set Default Proof Using "ForwardSearchInsertSemantics". (* use the named assumptions as the default for proofs in this section *)

Definition forward_search_insert_node N addr slots marker γimage γhistory γstate : iProp Σ := (* bundle the shared image invariant, writer mutex, and fixed fields of a forward search-and-insert node *)
  (forward_shared_inv N addr slots marker γimage γhistory ∗
   shared_forward_state_mutex N γimage γhistory addr γstate marker ∗
   addr.[ConcurrentFast.Node.t, "Records"] ↦□ slots ∗
   addr.[ConcurrentFast.Node.t, "LeftmostPtr"] ↦□ marker ∗
   addr.[ConcurrentFast.Node.t, "SiblingPtr"] ↦□ null ∗
   addr.[ConcurrentFast.Node.t, "SearchDirFlag"] ↦□ (W64 0))%I.

Global Instance forward_search_insert_node_persistent N addr slots marker γimage γhistory γstate : (* the node predicate can be retained and shared by multiple callers *)
  Persistent (forward_search_insert_node N addr slots marker γimage γhistory γstate).
Proof. unfold forward_search_insert_node, shared_forward_state_mutex, shared_forward_mutex. apply _. Qed. (* unfold exposes the shared invariant, mutex, and read-only fields so apply can infer persistence *)

Lemma wp_NewNode_search_insert N (capacity : w64) : (* {an admissible constructor capacity} NewNode {returns a shared forward node and the caller's share of its empty state} *)
  {{{ ⌜(0 < sint.Z capacity < 2^63 - 1)%Z⌝ }}}
    @! ConcurrentFast.NewNode #capacity
  {{{ addr slots marker γimage γhistory γstate, RET #addr;
    forward_search_insert_node N addr slots marker γimage γhistory γstate ∗
    ghost_var γstate (1/2) (empty_reader_state addr capacity) }}}.
Proof.
  iIntros (Φ) "%Hcapacity HΦ".
  iApply wp_fupd. (* iApply uses wp_fupd for the update rule for allocating or changing Iris resources before the code runs *)
  iApply (wp_NewNode_shared_forward N capacity with "[//]"). (* iApply uses wp_NewNode_shared_forward, which shows that the generated constructor creates an empty shared invariant and gives the writer its resources *)
  iNext. iIntros (addr marker slots γimage γhistory)
    "(%Hentry & #Hinvariant & Hwriter & Hlock)".
  set (image := new_node_image marker slots capacity).
  iDestruct "Hwriter" as "(#Hleft & #Hsibling & #Hslots & Hcount &
    #Hcapacity & #Hdir & Hrecords & Hwriter)".
  iMod (init_shared_forward_state_mutex N γimage γhistory ⊤ addr _ image Hentry (* iMod uses the update in init_shared_forward_state_mutex to obtain the resources for the next proof step *)
    with "Hlock [Hcount Hrecords Hwriter]") as (γstate) "(#Hmutex & Hstate)".
  { rewrite /shared_insert_image /image /new_node_image /=. iFrame "∗ #". }
  iModIntro. iApply ("HΦ" $! addr slots marker γimage γhistory γstate).
  unfold forward_search_insert_node. iFrame "∗ #".
Qed.

(** the search has no writable token. Its result has an image witness at
    or after the sample taken at call entry. The writer may publish any
    number of intermediate images between two reader loads *)
Lemma wp_LockFreeSearch_search_insert N addr slots marker γimage γhistory γstate (* {initialized atomics, a shared forward node, and an entry-sample continuation} LockFreeSearch {returns the pointer or nil and a nil sibling, with the entry resource and a valid search witness at or after entry} *)
    (query : w64) (Q : nat -> iProp Σ) :
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗
      forward_search_insert_node N addr slots marker γimage γhistory γstate ∗
      (∀ first state initial, forward_start_sample γhistory first state initial ={⊤}=∗ Q first) }}}
    @! ConcurrentFast.LockFreeSearch #addr #query
  {{{ (ptr : loc), RET (#ptr, #null);
      ∃ first, Q first ∗ forward_search_answer (forward_seen γhistory first) query ptr }}}.
Proof.
  iIntros (Φ) "(#Hatomic & #Hnode & Hsample) HΦ".
  iDestruct "Hnode" as "(#Hinv & _ & #Hslots & #Hmarker & #Hsibling & #Hdir)".
  iApply (wp_LockFreeSearch_shared_forward with "[$Hatomic $Hinv $Hslots $Hmarker $Hsibling $Hdir $Hsample] HΦ"). (* iApply uses wp_LockFreeSearch_shared_forward for the forward-search proof over the shared invariant and reader observations *)
Qed.

(** the writer token identifies the state at lock acquisition and is
    returned at the next abstract state so the rule can be iterated *)
Lemma wp_FASTInsert_search_insert N addr slots marker γimage γhistory γstate old (key : w64) (ptr : loc) : (* {fresh inputs, initialized packages, a shared forward node, and the caller's old-state share} FASTInsert {returns a legal result, the updated state share, and forward progress between its entry and exit images} *)
  WriteDurability.insert_input_fresh old marker key ptr ->
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗
      forward_search_insert_node N addr slots marker γimage γhistory γstate ∗
      ghost_var γstate (1/2) old }}}
    @! ConcurrentFast.FASTInsert #addr #key #ptr
  {{{ (ok : bool) new before after, RET #ok; ghost_var γstate (1/2) new ∗
      ⌜WDFastSpec.insert_step addr key ptr old ok new ∧
        forward_insert_entry addr old before ∧ forward_insert_entry addr new after ∧
        forward_insert_progress before after⌝ }}}.
Proof.
  iIntros (Hfresh Φ) "(#Hatomic & #Hsync & #Hnode & Hstate) HΦ".
  iDestruct "Hnode" as "(_ & #Hmutex & _)".
  iApply (wp_FASTInsert_shared_forward with "[$Hatomic $Hsync $Hmutex $Hstate] HΦ"); exact Hfresh. (* iApply uses wp_FASTInsert_shared_forward for the result and state-token contract for a complete shared insert *)
Qed.
(** the caller can retain the entry sample and the answer witness directly *)
Lemma wp_LockFreeSearch_search_insert_result N addr slots marker γimage γhistory γstate (query : w64) : (* {initialized atomics and a shared forward node} LockFreeSearch {returns the pointer or nil and a nil sibling, with the entry sample and a witnessed hit or miss at or after that sample} *)
  {{{ is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗
      forward_search_insert_node N addr slots marker γimage γhistory γstate }}}
    @! ConcurrentFast.LockFreeSearch #addr #query
  {{{ (ptr : loc), RET (#ptr, #null);
      ∃ first state initial, forward_start_sample γhistory first state initial ∗
        forward_search_answer (forward_seen γhistory first) query ptr }}}.
Proof.
  iIntros (Φ) "(#Hatomic & #Hnode) HΦ".
  iApply (wp_LockFreeSearch_search_insert N addr slots marker γimage γhistory γstate query (* iApply uses wp_LockFreeSearch_search_insert, which shows that a generated search returns an answer witnessed at or after entry, while preserving the caller's chosen entry-sample resource *)
    (fun first => ∃ state initial, forward_start_sample γhistory first state initial)%I
    with "[$Hatomic $Hnode]").
  { iIntros (first state initial) "Hentry". iModIntro. iExists state,initial. iExact "Hentry". } (* iExists packages the exact entry state and image as the retained entry-sample resource *)
  iNext. iIntros (ptr) "(%first & (%state & %initial & Hentry) & Hanswer)".
  iApply ("HΦ" $! ptr). iExists first,state,initial. iFrame.
Qed.

End ForwardSearchInsert.

