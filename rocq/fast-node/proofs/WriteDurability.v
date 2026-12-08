(** the Mailboat lemma [wp_writeBuf] in
    [../../Mailboat/src/Examples/MailServer/MailTriples.v] shows how to
    prove one write inside a larger function and then use it in a loop.
    1. [rewrite /writeBuf] exposes the function body.
    2. [iLöb as "IH" forall ...] sets up induction, and [wp_loop] exposes
       one iteration.
    3. [destruct compare_to] splits on the branch condition. One branch
       appends the remaining bytes and returns. The other appends one chunk
       and continues.
    4. In each branch, [wp_bind.] focuses on the next append call.
       [iApply (wp_append with "[$]")] proves that write. The continuing
       branch then applies [IH] with the updated file contents.
    The generated [FASTInsert] proof uses the same loop structure. The induction hypothesis covers subsequent
    iterations, and the branch conditions determine the address and value of the next store. For an ordinary Goose pointer
    assignment, [wp_bind (GoStore (go.PointerType go.byte) _)] focuses on the store, and [wp_apply] can locate the same expression. The front-insert branch in [../proofs/fast_proof.v] uses
    [wp_record_set_Ptr] and then continues with the fence and next store.
    [DurabilitySnapshot.v] proves the ownership changes of an ordinary
    Goose assignment with [wp_insert_image_word_store]. The rule opens
    and closes the invariant once around [PrepareWrite] and again around
    [FinishStore]. The per-store condition is [crash_image_old_or_new]
    for each image the storage contract permits. The branch continues from the updated image, and the loop induction
    hypothesis covers the next iteration *)

From New.golang Require Import theory. (* use the Goose model of Go and its Iris proof rules *)
From New.proof.sync Require Import atomic. (* use the proof rules for atomic loads, stores, and arithmetic *)
From Demo Require fast_bugfree_writeatomic. (* load the generated write-atomic FAST implementation *)
From stdpp Require Import list_relations. (* use list relations to reason about record order and membership *)
Require Import WDFastSpec. (* use the single-node specification for the write-atomic implementation *)

Module AtomicFast := Demo.fast_bugfree_writeatomic.fast. (* use the FAST Go package generated with atomic insert writes *)
Module Image := AtomicFast. (* use the same generated types for node and record images *)

(** these are the four atomic operations that change a node image in
    [FASTInsert]. The same operation can occur at more than one site *)
Inductive node_write := (* list the atomic writes that can change a node image during insertion *)
| WriteRecordKey (index : nat) (key : w64) (* replace the key at the given record index *)
| WriteRecordPointer (index : nat) (ptr : loc) (* replace the pointer at the given record index *)
| AddDirection (delta : w64) (* add the given amount to the direction flag *)
| AddCount (delta : w64). (* add the given amount to the record count *)

Local Definition with_records (image : node_image) records : node_image := (* replace the record list while keeping the node header *)
  {| image_node := image.(image_node); image_records := records |}.

Local Definition write_image header records : node_image := (* bundle a node header and its record list into one image *)
  {| image_node := header; image_records := records |}.

Definition add_direction (header : Image.Node.t) (delta : w64) : Image.Node.t := (* add the given amount to the search direction flag *)
  Image.Node.mk header.(Image.Node.LeftmostPtr') header.(Image.Node.Lock')
    header.(Image.Node.SiblingPtr') header.(Image.Node.Records') header.(Image.Node.Cnt')
    header.(Image.Node.NodeCapacity') (word.add header.(Image.Node.SearchDirFlag') delta).

Definition add_count (header : Image.Node.t) (delta : w64) : Image.Node.t := (* add the given amount to the record count *)
  Image.Node.mk header.(Image.Node.LeftmostPtr') header.(Image.Node.Lock')
    header.(Image.Node.SiblingPtr') header.(Image.Node.Records')
    (word.add header.(Image.Node.Cnt') delta)
    header.(Image.Node.NodeCapacity') header.(Image.Node.SearchDirFlag').

(** the functional update used to check the before and after images of
    one store. Each case replaces exactly one word *)
Definition apply_node_write (image : node_image) (write : node_write) : option node_image := (* apply one modeled write to an image, returning no image if a record index is missing *)
  let records := image.(image_records) in
  let header := image.(image_node) in
  match write with
  | WriteRecordKey i key =>
      option_map (fun record =>
        with_records image (<[i := Image.Record.mk key record.(Image.Record.Ptr')]> records))
        (records !! i)
  | WriteRecordPointer i ptr =>
      option_map (fun record =>
        with_records image (<[i := Image.Record.mk record.(Image.Record.Key') ptr]> records))
        (records !! i)
  | AddDirection delta =>
      Some {| image_node := add_direction header delta; image_records := records |}
  | AddCount delta =>
      Some {| image_node := add_count header delta; image_records := records |}
  end.

Lemma recoverable_node_image_add_direction state header records delta : (* {a recoverable node image} direction update {the image still represents the same state} *)
  recoverable_node_image state header records ->
  recoverable_node_image state (add_direction header delta) records.
Proof. unfold recoverable_node_image. cbn [add_direction]. done. Qed. (* unfold and cbn expose the recoverability conditions and reduce the direction-only header change *)

Lemma recoverable_node_image_add_count state header records delta : (* {a recoverable node image} count update {the image still represents the same state} *)
  recoverable_node_image state header records ->
  recoverable_node_image state (add_count header delta) records.
Proof. unfold recoverable_node_image. cbn [add_count]. done. Qed. (* unfold and cbn show that changing the count leaves each recoverability condition intact *)

Lemma clean_node_image_finish_count state header records : (* {a recoverable image with a correctly placed sentinel and a count one short} count increment {the image is clean} *)
  recoverable_node_image state header records ->
  sint.Z (word.add header.(Image.Node.Cnt') (W64 1)) = Z.of_nat (length state.(node_valid_pairs)) ->
  (exists sentinel, nth_error records (length state.(node_valid_pairs)) = Some sentinel /\
    sentinel.(Image.Record.Ptr') = null) ->
  clean_node_image state (add_count header (W64 1)) records.
Proof.
  intros Himage Hcount Hsentinel. unfold clean_node_image.
  split; first by apply recoverable_node_image_add_count. (* split separates recoverability after the count update from the matching count and sentinel conditions *)
  split; assumption.
Qed.

Local Lemma valid_pairs_change_masked_key left prefix suffix ptr old_key new_key : (* {equal non-nil pointers mask the target key} valid_pairs after a key change {the decoded pairs are unchanged} *)
  ptr ≠ null ->
  fold_left (fun _ record => record.(Image.Record.Ptr')) prefix left = ptr ->
  valid_pairs left (prefix ++ Image.Record.mk old_key ptr :: suffix) =
  valid_pairs left (prefix ++ Image.Record.mk new_key ptr :: suffix).
Proof.
  intros Hptr. revert left.
  induction prefix as [|record prefix IH]; intros left Hmask. (* induction follows the prefix while keeping the incoming left pointer general *)
  - simpl in Hmask. subst left.
    rewrite !valid_pairs_equal_pointers; done. (* rewrite uses the equal-pointer decoder rule at the masked slot *)
  - cbn [app fold_left valid_pairs] in *.
    case_decide; first reflexivity. (* case_decide splits the decidable proposition into a proof or a refutation *)
    rewrite (IH _ Hmask). reflexivity.
Qed.

(** pointer equality transports the sentinel and the occupied prefix when
    a store changes only a key word *)
Local Lemma split_records_same_pointers prefix sentinel suffix records : (* {two record lists have the same pointer sequence and one has a known sentinel split} record-list split {the other has the corresponding split with the same prefix and sentinel pointers} *)
  map Image.Record.Ptr' records = map Image.Record.Ptr' (prefix ++ sentinel :: suffix) ->
  exists prefix' sentinel' suffix',
    records = prefix' ++ sentinel' :: suffix' /\
    map Image.Record.Ptr' prefix' = map Image.Record.Ptr' prefix /\
    sentinel'.(Image.Record.Ptr') = sentinel.(Image.Record.Ptr').
Proof.
  revert records.
  induction prefix as [|first prefix IH]; intros [|record records] Hptrs; (* induction aligns the record list with the supplied prefix using equality of their pointer lists *)
    cbn [app List.map] in Hptrs; try discriminate.
  - injection Hptrs as Hptr _. (* injection derives equality of the arguments to the matching constructors *)
    exists [], record, records. simpl. auto.
  - injection Hptrs as Hptr Htail.
    destruct (IH _ Htail) as (prefix' & sentinel' & suffix' & -> & Hprefix & Hsentinel).
    exists (record :: prefix'), sentinel', suffix'. cbn [app List.map].
    rewrite Hptr Hprefix. auto.
Qed.

Local Lemma recoverable_node_image_change_masked_key (* {an image is recoverable and the key is masked by neighboring equal non-nil pointers} masked-key update {the updated image is recoverable for the same state} *)
    state header prefix suffix ptr old_key new_key :
  ptr ≠ null ->
  fold_left (fun _ record => record.(Image.Record.Ptr')) prefix
    header.(Image.Node.LeftmostPtr') = ptr ->
  recoverable_node_image state header (prefix ++ Image.Record.mk old_key ptr :: suffix) ->
  recoverable_node_image state header (prefix ++ Image.Record.mk new_key ptr :: suffix).
Proof.
  intros Hptr Hmask (Hwf & Hsibling & Hcapacity & Hlength & Hdecode &
    entries & sentinel & unused & Hsplit & Hsentinel & Hnonnull & Hduplicates).
  assert (Hptrs :
    map Image.Record.Ptr' (prefix ++ Image.Record.mk new_key ptr :: suffix) =
    map Image.Record.Ptr' (entries ++ sentinel :: unused)).
  { rewrite <- Hsplit. by rewrite !map_app. } (* rewrite shows that replacing a masked key leaves the pointer list and its sentinel split intact *)
  destruct (split_records_same_pointers _ _ _ _ Hptrs)
    as (entries' & sentinel' & unused' & Hsplit' & Hentries' & Hsentinel').
  unfold recoverable_node_image.
  refine (conj Hwf (conj Hsibling (conj Hcapacity (conj _ (conj _ _))))).
  - rewrite !length_app in Hlength |- *. exact Hlength.
  - rewrite <- (valid_pairs_change_masked_key _ _ _ _ old_key new_key Hptr Hmask).
    exact Hdecode.
  - exists entries', sentinel', unused'.
    rewrite Hsentinel' Hentries'. auto.
Qed.

(** for a synchronous word store, the storage contract permits an image
    from either before or after the store. Both images are checked against the same
    abstract insert endpoints *)
Definition insert_image_old_or_new (before after : State) (image : node_image) : Prop := (* an allowed image represents either the abstract state before the insert or the state after it *)
  recoverable_node_image before image.(image_node) image.(image_records) \/
  recoverable_node_image after image.(image_node) image.(image_records).

Definition masked_key_image header prefix suffix ptr key : node_image := (* build an image with the given key and pointer at the masked slot *)
  write_image header (prefix ++ Image.Record.mk key ptr :: suffix).

Lemma masked_key_store_crash_images before after header prefix suffix ptr old_key new_key : (* {an allowed image with a key masked by equal non-nil pointers} atomic masked-key store {either side of the store represents the old or new state} *)
  ptr ≠ null ->
  fold_left (fun _ record => record.(Image.Record.Ptr')) prefix
    header.(Image.Node.LeftmostPtr') = ptr ->
  insert_image_old_or_new before after (masked_key_image header prefix suffix ptr old_key) ->
  forall image,
    image = masked_key_image header prefix suffix ptr old_key \/
    image = masked_key_image header prefix suffix ptr new_key ->
    insert_image_old_or_new before after image.
Proof.
  intros Hptr Hmask Hsafe image [-> | ->]; first exact Hsafe. (* intros splits the two possible store images and reuses the safety hypothesis for the unchanged one *)
  unfold insert_image_old_or_new in *.
  cbn [masked_key_image write_image image_node image_records] in *.
  destruct Hsafe as [Hold | Hnew].
  - left. exact (recoverable_node_image_change_masked_key _ _ _ _ _ _ _ Hptr Hmask Hold).
  - right. exact (recoverable_node_image_change_masked_key _ _ _ _ _ _ _ Hptr Hmask Hnew).
Qed.

Local Definition last_pointer left (prefix : list Image.Record.t) : loc := (* find the pointer immediately before the next record, using the leftmost pointer for an empty prefix *)
  fold_left (fun _ record => record.(Image.Record.Ptr')) prefix left.

Local Lemma valid_pairs_after_prefix left prefix rest rest' : (* {two tails decode alike when started with the same final prefix pointer} valid_pairs with the common prefix {the complete lists decode alike} *)
  valid_pairs (last_pointer left prefix) rest =
    valid_pairs (last_pointer left prefix) rest' ->
  valid_pairs left (prefix ++ rest) = valid_pairs left (prefix ++ rest').
Proof.
  revert left. induction prefix as [|record prefix IH]; intros left Hrest. (* induction moves the left pointer through the common prefix before comparing the two tails *)
  - exact Hrest.
  - cbn [app valid_pairs last_pointer fold_left] in *.
    case_decide; first reflexivity. (* case_decide splits the decidable proposition into a proof or a refutation *)
    rewrite (IH _ Hrest). reflexivity. (* rewrite uses the induction hypothesis for the remaining list *)
Qed.

Local Lemma prefix_last_pointer left prefix : (* {a leftmost pointer and a list of prefix records} last_pointer {the result is the last element of the list of the leftmost pointer and prefix pointers} *)
  exists previous, left :: map Image.Record.Ptr' prefix = previous ++ [last_pointer left prefix].
Proof.
  revert left. induction prefix as [|record prefix IH]; intros left. (* induction identifies the last pointer of the growing prefix, including the original leftmost pointer *)
  - exists []. reflexivity.
  - destruct (IH record.(Image.Record.Ptr')) as [previous Hprevious].
    exists (left :: previous). cbn [app last_pointer fold_left List.map].
    simpl. by rewrite Hprevious.
Qed.

Local Lemma copied_last_pointer_shape left prefix tail key : (* {the old pointer sequence is distinct} copy the predecessor pointer into the target slot {the new sequence has one adjacent repeat and becomes distinct when one copy is removed} *)
  NoDup (left :: map Image.Record.Ptr' (prefix ++ tail)) ->
  let ptr := last_pointer left prefix in
  exists previous repeated rest,
    left :: map Image.Record.Ptr' (prefix ++ Image.Record.mk key ptr :: tail) =
      previous ++ repeated :: repeated :: rest /\
    NoDup (previous ++ repeated :: rest).
Proof.
  intros Hunique ptr.
  destruct (prefix_last_pointer left prefix) as [previous Hprevious]. (* destruct uses prefix_last_pointer, which shows that the pointer before the next record is the last pointer in the prefix including the leftmost pointer *)
  change (left :: map Image.Record.Ptr' prefix = previous ++ [ptr]) in Hprevious.
  exists previous, ptr, (map Image.Record.Ptr' tail).
  rewrite map_app in Hunique.
  rewrite map_app. simpl.
  change (NoDup ((left :: map Image.Record.Ptr' prefix) ++ map Image.Record.Ptr' tail)) in Hunique.
  change (((left :: map Image.Record.Ptr' prefix) ++ ptr :: map Image.Record.Ptr' tail) =
      previous ++ ptr :: ptr :: map Image.Record.Ptr' tail /\
    NoDup (previous ++ ptr :: map Image.Record.Ptr' tail)).
  rewrite Hprevious -app_assoc /= in Hunique.
  rewrite Hprevious -app_assoc /=. auto.
Qed.

Local Lemma recoverable_node_image_with_records state header records entries sentinel unused : (* {a recoverable image and equally long replacement records with the same decoded pairs and a valid sentinel layout} record-list replacement {the replacement image is recoverable for the original state} *)
  recoverable_node_image state header records ->
  length (entries ++ sentinel :: unused) = length records ->
  valid_pairs header.(Image.Node.LeftmostPtr') (entries ++ sentinel :: unused) =
    valid_pairs header.(Image.Node.LeftmostPtr') records ->
  sentinel.(Image.Record.Ptr') = null ->
  ~ In null (map Image.Record.Ptr' entries) ->
  let ptrs := header.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' entries in
  (NoDup ptrs \/ exists previous ptr rest,
     ptrs = previous ++ ptr :: ptr :: rest /\ NoDup (previous ++ ptr :: rest)) ->
  recoverable_node_image state header (entries ++ sentinel :: unused).
Proof.
  intros (Hwf & Hsibling & Hcapacity & Hlength & Hdecode & _) Hlen Hsame Hnil Hnonnull ptrs Hshape.
  unfold recoverable_node_image. rewrite Hlen Hsame. (* unfold and rewrite transfer the old image’s length and decoded contents to the replacement records *)
  refine (conj Hwf (conj Hsibling (conj Hcapacity (conj Hlength (conj Hdecode _))))).
  exists entries, sentinel, unused. auto.
Qed.

(** copying nil one slot beyond the current sentinel leaves that sentinel
    and the decoded contents intact *)
Lemma recoverable_node_image_prepare_sentinel state header entries sentinel spare unused : (* {a recoverable image with distinct occupied pointers and a spare slot after the sentinel} clear the spare pointer {the next sentinel is prepared and the old state stays recoverable} *)
  sentinel.(Image.Record.Ptr') = null ->
  ~ In null (map Image.Record.Ptr' entries) ->
  NoDup (header.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' entries) ->
  recoverable_node_image state header (entries ++ sentinel :: spare :: unused) ->
  recoverable_node_image state header
    (entries ++ sentinel :: Image.Record.mk spare.(Image.Record.Key') null :: unused).
Proof.
  intros Hnil Hnonnull Hunique Himage.
  eapply recoverable_node_image_with_records; [exact Himage | | | exact Hnil | exact Hnonnull |]. (* eapply uses recoverable_node_image_with_records for the representation rule for a replacement record list with the same decoded contents *)
  - by rewrite !length_app.
  - apply valid_pairs_after_prefix. rewrite !valid_pairs_nil_right_pointer; done. (* rewrite uses valid_pairs_nil_right_pointer for the decoder stopping rule at a nil right pointer *)
  - by left.
Qed.

(** on the first iteration, or on an empty front insert, the destination
    is the old sentinel. Copying the preceding pointer masks the slot and
    leaves the prepared sentinel immediately after it *)
Lemma recoverable_node_image_mask_old_sentinel state header prefix sentinel next unused : (* {a recoverable image with two nil sentinels and a non-nil predecessor} mask the old sentinel {the old state stays recoverable with the next sentinel in place} *)
  let left := header.(Image.Node.LeftmostPtr') in
  let ptr := last_pointer left prefix in
  ptr ≠ null ->
  sentinel.(Image.Record.Ptr') = null ->
  next.(Image.Record.Ptr') = null ->
  ~ In null (map Image.Record.Ptr' prefix) ->
  NoDup (left :: map Image.Record.Ptr' prefix) ->
  recoverable_node_image state header (prefix ++ sentinel :: next :: unused) ->
  recoverable_node_image state header
    (prefix ++ Image.Record.mk sentinel.(Image.Record.Key') ptr :: next :: unused).
Proof.
  intros left ptr Hptr Hnil Hnext Hnonnull Hunique Himage.
  replace (prefix ++ Image.Record.mk sentinel.(Image.Record.Key') ptr :: next :: unused)
    with ((prefix ++ [Image.Record.mk sentinel.(Image.Record.Key') ptr]) ++ next :: unused)
    by now rewrite <- app_assoc.
  eapply recoverable_node_image_with_records; [exact Himage | | | exact Hnext | |]. (* eapply uses recoverable_node_image_with_records for the representation rule for a replacement record list with the same decoded contents *)
  - rewrite !length_app /=. lia.
  - rewrite <- app_assoc. apply valid_pairs_after_prefix. (* apply uses valid_pairs_after_prefix, which shows that if two tails decode alike after a prefix, they decode alike with the prefix attached *)
    change (valid_pairs ptr (Image.Record.mk sentinel.(Image.Record.Key') ptr :: next :: unused) =
            valid_pairs ptr (sentinel :: next :: unused)).
    rewrite valid_pairs_equal_pointers; [|done|done]. (* rewrite uses valid_pairs_equal_pointers for the decoder rule that skips a record masked by equal pointers *)
    rewrite !valid_pairs_nil_right_pointer; done. (* rewrite uses valid_pairs_nil_right_pointer for the decoder stopping rule at a nil right pointer *)
  - rewrite map_app List.in_app_iff /=. naive_solver.
  - right. apply (copied_last_pointer_shape left prefix [] _).
    by rewrite app_nil_r.
Qed.

(** the next slot contains a copy of the destination's old pair.
    This pointer store unmasks the copy and masks the destination. The
    case also applies at slot zero when the prefix is empty *)
Lemma recoverable_node_image_move_mask state header prefix tail sentinel unused key copied_ptr : (* {a recoverable image with two copies of a moved record and distinct predecessor and copied pointers} move the mask {the destination is masked, the copy is exposed, and the old state stays recoverable} *)
  let left := header.(Image.Node.LeftmostPtr') in
  let ptr := last_pointer left prefix in
  let copied := Image.Record.mk key copied_ptr in
  let masked := Image.Record.mk key ptr in
  ptr ≠ null -> copied_ptr ≠ null -> ptr ≠ copied_ptr ->
  sentinel.(Image.Record.Ptr') = null ->
  ~ In null (map Image.Record.Ptr' (prefix ++ copied :: tail)) ->
  NoDup (left :: map Image.Record.Ptr' (prefix ++ copied :: tail)) ->
  recoverable_node_image state header (prefix ++ copied :: copied :: tail ++ sentinel :: unused) ->
  recoverable_node_image state header (prefix ++ masked :: copied :: tail ++ sentinel :: unused).
Proof.
  intros left ptr copied masked Hptr Hcopied Hdistinct Hnil Hnonnull Hunique Himage.
  replace (prefix ++ masked :: copied :: tail ++ sentinel :: unused)
    with ((prefix ++ masked :: copied :: tail) ++ sentinel :: unused)
    by now rewrite <- app_assoc.
  eapply recoverable_node_image_with_records; [exact Himage | | | exact Hnil | |]. (* eapply uses recoverable_node_image_with_records for the representation rule for a replacement record list with the same decoded contents *)
  - rewrite !length_app /= length_app /=. lia.
  - rewrite <- app_assoc. apply valid_pairs_after_prefix. (* apply uses valid_pairs_after_prefix, which shows that if two tails decode alike after a prefix, they decode alike with the prefix attached *)
    change (valid_pairs ptr (masked :: copied :: tail ++ sentinel :: unused) =
            valid_pairs ptr (copied :: copied :: tail ++ sentinel :: unused)).
    cbn [valid_pairs masked copied Image.Record.Ptr' Image.Record.Key'].
    repeat case_decide; congruence.
  - rewrite map_app List.in_app_iff /= in Hnonnull.
    rewrite map_app List.in_app_iff /=. naive_solver.
  - right. exact (copied_last_pointer_shape left prefix (copied :: tail) key Hunique).
Qed.

Local Definition record_pair (record : Image.Record.t) : w64 * loc := (* read a record as a key and pointer pair *)
  (record.(Image.Record.Key'), record.(Image.Record.Ptr')).

Local Lemma valid_pairs_unmasked_prefix left entries sentinel unused : (* {distinct occupied pointers followed by a nil sentinel} valid_pairs {the decoder returns the key-pointer pair of every occupied record} *)
  NoDup (left :: map Image.Record.Ptr' entries) ->
  ~ In null (map Image.Record.Ptr' entries) ->
  sentinel.(Image.Record.Ptr') = null ->
  valid_pairs left (entries ++ sentinel :: unused) = map record_pair entries.
Proof.
  revert left. induction entries as [|record entries IH]; intros left Hunique Hnonnull Hnil. (* induction decodes each entry before the sentinel using distinct non-nil pointers *)
  - by apply valid_pairs_nil_right_pointer. (* apply uses valid_pairs_nil_right_pointer for the decoder stopping rule at a nil right pointer *)
  - simpl in Hunique, Hnonnull |- *.
    change (valid_pairs left (record :: entries ++ sentinel :: unused) =
      record_pair record :: map record_pair entries).
    apply stdpp.list_relations.list.NoDup_cons in Hunique as [Hfresh Htail]. (* apply uses stdpp.list_relations.list.NoDup_cons for the fact that the head is absent from the tail, whose elements are distinct *)
    rewrite valid_pairs_different_pointers. (* rewrite uses valid_pairs_different_pointers for the decoder rule that retains a visible record *)
    + unfold record_pair. f_equal. apply IH; [exact Htail | naive_solver | exact Hnil].
    + naive_solver.
    + intro Heq. subst left. apply Hfresh. by left.
Qed.

(** publishing uses the key already written into the masked slot. The
    loop facts identify the prefix and suffix of the intended result.
    Freshness of the new value supplies uniqueness of the published layout *)
Lemma recoverable_node_image_publish old new header prefix suffix sentinel unused key ptr : (* {a recoverable masked slot and a fresh pointer producing the specified new pairs} publish the pointer {the resulting image represents the new state} *)
  let left := header.(Image.Node.LeftmostPtr') in
  let masked := Image.Record.mk key (last_pointer left prefix) in
  let published := Image.Record.mk key ptr in
  recoverable_node_image old header (prefix ++ masked :: suffix ++ sentinel :: unused) ->
  state_wf new ->
  new.(node_capacity) = old.(node_capacity) ->
  new.(node_valid_pairs) = map record_pair (prefix ++ published :: suffix) ->
  sentinel.(Image.Record.Ptr') = null ->
  ptr ≠ null ->
  ~ In null (map Image.Record.Ptr' (prefix ++ suffix)) ->
  NoDup (left :: map Image.Record.Ptr' (prefix ++ suffix)) ->
  ptr ∉ (left :: map Image.Record.Ptr' (prefix ++ suffix)) ->
  recoverable_node_image new header (prefix ++ published :: suffix ++ sentinel :: unused).
Proof.
  intros left masked published (_ & Hsibling & Hcapacity & Hlength & _) Hwf Hcap Hnew Hnil Hptr Hnonnull Hunique Hfresh.
  assert (NoDup (left :: map Image.Record.Ptr' (prefix ++ published :: suffix))) as Hpublished.
  {
    rewrite map_app in Hunique, Hfresh.
    rewrite map_app. simpl.
    change (NoDup ((left :: map Image.Record.Ptr' prefix) ++ map Image.Record.Ptr' suffix)) in Hunique.
    change (ptr ∉ ((left :: map Image.Record.Ptr' prefix) ++ map Image.Record.Ptr' suffix)) in Hfresh.
    change (NoDup ((left :: map Image.Record.Ptr' prefix) ++ ptr :: map Image.Record.Ptr' suffix)).
    rewrite stdpp.list_relations.list.NoDup_app in Hunique. (* rewrite uses stdpp.list_relations.list.NoDup_app for the distinctness conditions for each part and across the concatenation *)
    rewrite stdpp.list_relations.list.NoDup_app.
    destruct Hunique as (Hprefix & Hdisjoint & Hsuffix).
    split; first exact Hprefix. split.
    - intros v Hv [Hvptr | Hvsuffix]%elem_of_cons.
      + subst v. apply Hfresh. apply elem_of_app. by left.
      + exact (Hdisjoint v Hv Hvsuffix).
    - apply stdpp.list_relations.list.NoDup_cons. split; last exact Hsuffix. (* apply uses stdpp.list_relations.list.NoDup_cons for the fact that the head is absent from the tail, whose elements are distinct *)
      intros Hin. apply Hfresh. apply elem_of_app. by right.
  }
  assert (~ In null (map Image.Record.Ptr' (prefix ++ published :: suffix))) as Hnonzero.
  { rewrite map_app List.in_app_iff /= in Hnonnull.
    rewrite map_app List.in_app_iff /=. naive_solver. }
  unfold recoverable_node_image. rewrite Hcap.
  refine (conj Hwf (conj Hsibling (conj Hcapacity (conj _ (conj _ _))))).
  - rewrite !length_app /= in Hlength |- *. exact Hlength.
  - change (valid_pairs left (prefix ++ (published :: suffix) ++ sentinel :: unused) =
      new.(node_valid_pairs)).
    rewrite (app_assoc prefix (published :: suffix) (sentinel :: unused)).
    rewrite (valid_pairs_unmasked_prefix _ _ _ _ Hpublished Hnonzero Hnil).
    symmetry. exact Hnew.
  - exists (prefix ++ published :: suffix), sentinel, unused.
    split; first now rewrite <- app_assoc.
    split; first exact Hnil. split; first exact Hnonzero.
    by left.
Qed.

Section MaskedKeyStore. (* prove how the generated atomic stores affect the node image *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection WriteSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "WriteSemantics". (* use the named assumptions as the default for proofs in this section *)

(** this fragment contains the store of the argument [key] at slot [i+1]. The other key
    store in the loop reads the key of slot [i], and the front case writes
    slot zero. The fragment includes computing the address and value *)
Definition insert_masked_key_store : lang.goose_lang.expr := (* extract the atomic store that writes the new key into the masked loop slot *)
  ltac:(let body := eval unfold AtomicFast.FASTInsertⁱᵐᵖˡ in AtomicFast.FASTInsertⁱᵐᵖˡ in
    match body with
    | context[App (Rec BAnon ?a0 (App (Rec BAnon ?a1 (App (App ?fn ?v0) ?v1)) ?value)) ?address] =>
        lazymatch fn with context[@atomic.StoreUint64 _ _] =>
          lazymatch value with context[Var "key"] =>
            lazymatch address with context[Var "i"] =>
              exact (App (Rec BAnon a0 (App (Rec BAnon a1 (App (App fn v0) v1)) value)) address)
            end
          end
        end
    end).

(** the loop branches contain identical pointer-copy expressions. The
    remaining store expressions are distinct *)
Inductive insert_store_site := (* name each atomic write site in the generated insert call *)
| InsertDirection | InsertSentinel | InsertLoopCopyPointer | InsertLoopCopyKey (* name the direction update, sentinel preparation, and the two writes that copy a loop record *)
| InsertLoopKey | InsertLoopPublish | InsertFrontMask | InsertFrontKey (* name the key and publication writes inside the loop and the first two writes for front insertion *)
| InsertFrontPublish | InsertCount. (* name front publication and the final count update *)

Local Ltac extract_insert_store body inspect := (* match a generated atomic store together with the code that computes its operands *)
  match body with
  | context[App (Rec BAnon ?a0 (App (Rec BAnon ?a1 (App (App ?fn ?v0) ?v1)) ?src)) ?dst] =>
      let fragment := constr:(App (Rec BAnon a0 (App (Rec BAnon a1 (App (App fn v0) v1)) src)) dst) in
      inspect fn dst src fragment
  end.

Local Ltac find_insert_store inspect := (* look for a matching store in the generated insert body *)
  let body := eval unfold AtomicFast.FASTInsertⁱᵐᵖˡ in AtomicFast.FASTInsertⁱᵐᵖˡ in
  extract_insert_store body inspect.

Definition insert_store_expr (site : insert_store_site) : expr := (* select the generated store expression for a given write site *)
  match site with
  | InsertDirection => ltac:(find_insert_store ltac:(fun fn dst src fragment =>
      lazymatch fn with context[@atomic.AddUint64 _ _] => exact fragment end))
  | InsertSentinel => ltac:(find_insert_store ltac:(fun fn dst src fragment =>
      lazymatch fn with context[@atomic.StorePointer _ _] =>
        lazymatch src with context["Cnt"%go] => exact fragment end
      end))
  | InsertLoopCopyPointer => ltac:(
      let body := eval unfold AtomicFast.FASTInsertⁱᵐᵖˡ in AtomicFast.FASTInsertⁱᵐᵖˡ in
      match body with
      | context[(if: ?condition then ?yes else ?no)%E] =>
          lazymatch condition with context[Var "i"] =>
            let inspect := ltac:(fun fn dst src fragment =>
              lazymatch fn with context[@atomic.StorePointer _ _] =>
                lazymatch src with context[Var "i"] => exact fragment end
              end) in
            let shift := constr:(ltac:(extract_insert_store yes inspect) : expr) in
            let insert := constr:(ltac:(extract_insert_store no inspect) : expr) in
            unify shift insert; exact shift
          end
      end)
  | InsertLoopCopyKey => ltac:(find_insert_store ltac:(fun fn dst src fragment =>
      lazymatch fn with context[@atomic.StoreUint64 _ _] =>
        lazymatch src with context[Var "i"] => exact fragment end
      end))
  | InsertLoopKey => insert_masked_key_store
  | InsertLoopPublish => ltac:(find_insert_store ltac:(fun fn dst src fragment =>
      lazymatch fn with context[@atomic.StorePointer _ _] =>
        lazymatch dst with context[Var "i"] =>
          lazymatch src with context[Var "ptr"] => exact fragment end
        end
      end))
  | InsertFrontMask => ltac:(find_insert_store ltac:(fun fn dst src fragment =>
      lazymatch fn with context[@atomic.StorePointer _ _] =>
        lazymatch src with context["LeftmostPtr"%go] => exact fragment end
      end))
  | InsertFrontKey => ltac:(find_insert_store ltac:(fun fn dst src fragment =>
      lazymatch fn with context[@atomic.StoreUint64 _ _] =>
        lazymatch dst with context[(#(W64 0))%E] =>
          lazymatch src with context[Var "key"] => exact fragment end
        end
      end))
  | InsertFrontPublish => ltac:(find_insert_store ltac:(fun fn dst src fragment =>
      lazymatch fn with context[@atomic.StorePointer _ _] =>
        lazymatch dst with context[(#(W64 0))%E] =>
          lazymatch src with context[Var "ptr"] => exact fragment end
        end
      end))
  | InsertCount => ltac:(find_insert_store ltac:(fun fn dst src fragment =>
      lazymatch fn with context[@atomic.AddInt64 _ _] => exact fragment end))
  end.

Local Definition owns_records slots (records : list Image.Record.t) : iProp Σ := (* describe ownership of the key and pointer words in every record slot *)
  [∗ list] i ↦ record ∈ records,
    let slot := slice_index_ref AtomicFast.Record.t (Z.of_nat i) slots in
    slot.[AtomicFast.Record.t, "Key"] ↦ record.(Image.Record.Key') ∗
    slot.[AtomicFast.Record.t, "Ptr"] ↦ record.(Image.Record.Ptr').

(** the caller supplies the node fields under its writer lock. The
    atomic key update leaves these fields and the slice descriptor intact *)
Local Definition owns_node_fields addr (header : Image.Node.t) : iProp Σ := (* describe ownership of the node header fields tracked by the insert proof *)
  (addr.[AtomicFast.Node.t, "LeftmostPtr"] ↦ header.(Image.Node.LeftmostPtr') ∗
   addr.[AtomicFast.Node.t, "SiblingPtr"] ↦ header.(Image.Node.SiblingPtr') ∗
   addr.[AtomicFast.Node.t, "Cnt"] ↦ header.(Image.Node.Cnt') ∗
   addr.[AtomicFast.Node.t, "NodeCapacity"] ↦ header.(Image.Node.NodeCapacity') ∗
   addr.[AtomicFast.Node.t, "SearchDirFlag"] ↦ header.(Image.Node.SearchDirFlag'))%I.

Definition owns_write_image addr (image : node_image) : iProp Σ := (* tie an image to the heap by owning its slice field, header fields, and record words *)
  let header := image.(image_node) in
  let slots := header.(Image.Node.Records') in
  (addr.[AtomicFast.Node.t, "Records"] ↦ slots ∗ owns_node_fields addr header ∗
    owns_records slots image.(image_records))%I.

(** the resolved atomic calls, after the generated code has computed
    the addresses, indices, and values of their arguments *)
Definition atomic_node_write addr slots (write : node_write) : expr := (* construct the atomic call for one modeled node write *)
  match write with
  | WriteRecordKey i key =>
      (@! atomic.StoreUint64
        #((slice_index_ref AtomicFast.Record.t (Z.of_nat i) slots).[AtomicFast.Record.t, "Key"])
        #key)%E
  | WriteRecordPointer i ptr =>
      (@! atomic.StorePointer
        #((slice_index_ref AtomicFast.Record.t (Z.of_nat i) slots).[AtomicFast.Record.t, "Ptr"])
        #ptr)%E
  | AddDirection delta =>
      (@! atomic.AddUint64 #addr.[AtomicFast.Node.t, "SearchDirFlag"] #delta)%E
  | AddCount delta =>
      (@! atomic.AddInt64 #addr.[AtomicFast.Node.t, "Cnt"] #delta)%E
  end.

Definition atomic_node_write_result (image : node_image) (write : node_write) : val := (* compute the return value of the modeled atomic call *)
  match write with
  | WriteRecordKey _ _ | WriteRecordPointer _ _ => #()
  | AddDirection delta => #(word.add image.(image_node).(Image.Node.SearchDirFlag') delta)
  | AddCount delta => #(word.add image.(image_node).(Image.Node.Cnt') delta)
  end.

(** just as in [event_valid] in Verus, the final ownership assertion
    describes exactly the image computed by the one-word update *)
Lemma wp_atomic_node_write addr before write after : (* {the atomic package is initialized, the before-image is owned, and the modeled write gives the after-image} atomic_node_write {returns the modeled result and transfers ownership to the after-image} *)
  apply_node_write before write = Some after ->
  {{{ is_pkg_init atomic ∗ owns_write_image addr before }}}
    atomic_node_write addr before.(image_node).(Image.Node.Records') write
  {{{ RET atomic_node_write_result before write; owns_write_image addr after }}}.
Proof.
  intros Hwrite. iIntros (Φ) "(#Hinit & Himage) HΦ".
  destruct before as [header records].
  iDestruct "Himage" as "(Hdescriptor & Hfields & Hslots)".
  destruct write as [index key | index ptr | delta | delta]; (* destruct handles the distinct atomic write operations separately *)
    cbn [apply_node_write atomic_node_write atomic_node_write_result image_node image_records] in Hwrite |- *.
  - destruct (records !! index) as [record |] eqn:Hrecord; last discriminate. (* destruct separates the record returned by lookup from the missing-index case *)
    injection Hwrite as <-. (* injection derives equality of the arguments to the matching constructors *)
    iEval (unfold owns_records) in "Hslots".
    iDestruct (big_sepL_insert_acc _ _ _ _ Hrecord with "Hslots") as "([Hkey Hptr] & Hput)". (* iDestruct uses big_sepL_insert_acc for access to the target record and a way to rebuild ownership after replacing it *)
    wp_apply wp_StoreUint64. (* wp_apply uses wp_StoreUint64 for the atomic key store, returning ownership with the replacement value *)
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>". (* iApply uses fupd_mask_intro for the mask change required by the atomic rule, with a token to restore the mask *)
    iExists record.(Image.Record.Key'). iFrame "Hkey".
    iIntros "Hkey". iMod "Hmask" as "_". iModIntro.
    iApply "HΦ". rewrite /owns_write_image /with_records /=.
    iFrame "Hdescriptor Hfields".
    iApply ("Hput" $! (Image.Record.mk key record.(Image.Record.Ptr')) with "[$Hkey $Hptr]").
  - destruct (records !! index) as [record |] eqn:Hrecord; last discriminate.
    injection Hwrite as <-.
    iEval (unfold owns_records) in "Hslots".
    iDestruct (big_sepL_insert_acc _ _ _ _ Hrecord with "Hslots") as "([Hkey Hptr] & Hput)".
    wp_apply wp_StorePointer. (* wp_apply uses wp_StorePointer for the atomic pointer store, returning ownership with the replacement pointer *)
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>".
    iExists record.(Image.Record.Ptr'). iFrame "Hptr".
    iIntros "Hptr". iMod "Hmask" as "_". iModIntro.
    iApply "HΦ". rewrite /owns_write_image /with_records /=.
    iFrame "Hdescriptor Hfields".
    iApply ("Hput" $! (Image.Record.mk record.(Image.Record.Key') ptr) with "[$Hkey $Hptr]").
  - injection Hwrite as <-.
    iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
    wp_apply wp_AddUint64. (* wp_apply uses wp_AddUint64 for the atomic unsigned addition, exposing the updated value and cell ownership *)
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>".
    iExists header.(Image.Node.SearchDirFlag'). iFrame "Hdirection".
    iIntros "Hdirection". iMod "Hmask" as "_". iModIntro.
    iApply "HΦ". rewrite /owns_write_image /owns_node_fields /add_direction /=.
    iFrame.
  - injection Hwrite as <-.
    iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
    wp_apply wp_AddInt64. (* wp_apply uses wp_AddInt64 for the atomic signed addition, exposing the updated value and cell ownership *)
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>".
    iExists header.(Image.Node.Cnt'). iFrame "Hcount".
    iIntros "Hcount". iMod "Hmask" as "_". iModIntro.
    iApply "HΦ". rewrite /owns_write_image /owns_node_fields /add_count /=.
    iFrame.
Qed.

(** the old-or-new condition covers every image allowed by the before-or-after contract for one
    atomic write. The WP gives ownership of the computed after-image *)
Lemma wp_atomic_node_write_old_or_new addr old new before write after : (* {the modeled write maps the owned before-image to the after-image and both images are allowed} atomic_node_write {returns the modeled result and after-image ownership, and both possible images are old or new} *)
  apply_node_write before write = Some after ->
  insert_image_old_or_new old new before ->
  insert_image_old_or_new old new after ->
  {{{ is_pkg_init atomic ∗ owns_write_image addr before }}}
    atomic_node_write addr before.(image_node).(Image.Node.Records') write
  {{{ RET atomic_node_write_result before write;
      owns_write_image addr after ∗
      ⌜forall image, image = before \/ image = after -> insert_image_old_or_new old new image⌝ }}}.
Proof.
  intros Hwrite Hbefore Hafter. iIntros (Φ) "Himage HΦ".
  wp_apply (wp_atomic_node_write _ _ _ _ Hwrite with "Himage"). (* wp_apply uses wp_atomic_node_write for the modeled one-word update and ownership of its resulting image *)
  iIntros "Himage". iApply "HΦ". iFrame. iPureIntro.
  intros image [-> | ->]; assumption.
Qed.

Local Lemma insert_record_at_split (prefix suffix : list Image.Record.t) old updated : (* {a record list split into a prefix, a target record, and a suffix} list insertion at the prefix length {the replacement changes only the target record} *)
  <[length prefix := updated]> (prefix ++ old :: suffix) = prefix ++ updated :: suffix.
Proof.
  replace (length prefix) with (length prefix + 0)%nat at 1 by lia. (* replace puts the expression in the form expected by the next lemma, with a separate equality goal *)
  by rewrite insert_app_r. (* rewrite uses insert_app_r for the update rule for an index in the suffix of a concatenation *)
Qed.

Local Lemma apply_node_write_pointer_at_split header prefix record suffix ptr : (* {a record at the index immediately after a prefix} apply_node_write for a pointer store {only that record's pointer is replaced} *)
  apply_node_write (write_image header (prefix ++ record :: suffix))
    (WriteRecordPointer (length prefix) ptr) =
  Some (write_image header (prefix ++ Image.Record.mk record.(Image.Record.Key') ptr :: suffix)).
Proof.
  cbn [apply_node_write write_image image_node image_records].
  rewrite list_lookup_middle; last reflexivity. (* rewrite uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
  cbn [option_map with_records image_node]. by rewrite insert_record_at_split.
Qed.

Local Lemma apply_node_write_key_at_split header prefix record suffix key : (* {a record at the index immediately after a prefix} apply_node_write for a key store {only that record's key is replaced} *)
  apply_node_write (write_image header (prefix ++ record :: suffix))
    (WriteRecordKey (length prefix) key) =
  Some (write_image header (prefix ++ Image.Record.mk key record.(Image.Record.Ptr') :: suffix)).
Proof.
  cbn [apply_node_write write_image image_node image_records].
  rewrite list_lookup_middle; last reflexivity. (* rewrite uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
  cbn [option_map with_records image_node]. by rewrite insert_record_at_split.
Qed.

(** these triples apply at the atomic call once the Go operands have
    been evaluated. The two loop pointer copies use [wp_insert_mask_old_sentinel]
    on the first iteration and [wp_insert_move_mask] on later iterations.
    The front pointer copy uses the corresponding case with an empty prefix.
    All three key stores use [wp_insert_write_masked_key]. Both value pointer
    stores use [wp_insert_publish] *)
Lemma wp_insert_add_direction addr state header records : (* {owned recoverable contents and an initialized atomic package} atomic direction increment {returns the incremented flag and ownership of an image representing the same state} *)
  recoverable_node_image state header records ->
  {{{ is_pkg_init atomic ∗ owns_write_image addr (write_image header records) }}}
    atomic_node_write addr header.(Image.Node.Records') (AddDirection (W64 1))
  {{{ RET #(word.add header.(Image.Node.SearchDirFlag') (W64 1));
      owns_write_image addr (write_image (add_direction header (W64 1)) records) ∗
      ⌜recoverable_node_image state (add_direction header (W64 1)) records⌝ }}}.
Proof.
  intros Himage. iIntros (Φ) "Himage HΦ".
  wp_apply (wp_atomic_node_write _ (write_image header records) (AddDirection (W64 1)) (* wp_apply instantiates wp_atomic_node_write for the direction counter increment *)
    _ eq_refl with "Himage").
  iIntros "Himage". iApply "HΦ". iFrame. iPureIntro.
  by apply recoverable_node_image_add_direction. (* apply uses recoverable_node_image_add_direction for recoverability after changing just the direction field *)
Qed.

Lemma wp_insert_prepare_sentinel addr state header entries sentinel spare unused : (* {owned recoverable contents with a spare slot beyond the current sentinel} atomic sentinel preparation {clears the spare pointer and returns an owned image representing the old state} *)
  sentinel.(Image.Record.Ptr') = null ->
  ~ In null (map Image.Record.Ptr' entries) ->
  NoDup (header.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' entries) ->
  recoverable_node_image state header (entries ++ sentinel :: spare :: unused) ->
  let before := write_image header (entries ++ sentinel :: spare :: unused) in
  let after := write_image header
    (entries ++ sentinel :: Image.Record.mk spare.(Image.Record.Key') null :: unused) in
  {{{ is_pkg_init atomic ∗ owns_write_image addr before }}}
    atomic_node_write addr header.(Image.Node.Records')
      (WriteRecordPointer (length entries + 1) null)
  {{{ RET #(); owns_write_image addr after ∗
      ⌜recoverable_node_image state header after.(image_records)⌝ }}}.
Proof.
  intros Hnil Hnonnull Hunique Himage before after.
  iIntros (Φ) "Himage HΦ".
  assert (Hwrite : apply_node_write before (WriteRecordPointer (length entries + 1) null) = Some after). (* assert states the exact modeled change in the targeted slot or field *)
  { subst before after.
    rewrite (app_assoc entries [sentinel] (spare :: unused)).
    rewrite (app_assoc entries [sentinel] (Image.Record.mk spare.(Image.Record.Key') null :: unused)).
    replace (length entries + 1)%nat with (length (entries ++ [sentinel])) by now rewrite length_app.
    apply apply_node_write_pointer_at_split. } (* apply uses apply_node_write_pointer_at_split for the pointer update at the slot after the unchanged prefix *)
  wp_apply (wp_atomic_node_write _ _ _ _ Hwrite with "Himage"). (* wp_apply uses wp_atomic_node_write for the modeled one-word update and ownership of its resulting image *)
  iIntros "Himage". iApply "HΦ". iFrame. iPureIntro.
  by apply recoverable_node_image_prepare_sentinel. (* apply uses recoverable_node_image_prepare_sentinel, which shows that clearing a spare slot after the current sentinel keeps the old contents recoverable *)
Qed.

Lemma wp_insert_mask_old_sentinel addr state header prefix sentinel next unused : (* {owned old contents with two nil sentinels and a non-nil predecessor} atomic old-sentinel mask store {replaces the old sentinel pointer and returns the recoverable old contents} *)
  let left := header.(Image.Node.LeftmostPtr') in
  let ptr := last_pointer left prefix in
  ptr ≠ null ->
  sentinel.(Image.Record.Ptr') = null ->
  next.(Image.Record.Ptr') = null ->
  ~ In null (map Image.Record.Ptr' prefix) ->
  NoDup (left :: map Image.Record.Ptr' prefix) ->
  recoverable_node_image state header (prefix ++ sentinel :: next :: unused) ->
  let before := write_image header (prefix ++ sentinel :: next :: unused) in
  let after := write_image header
    (prefix ++ Image.Record.mk sentinel.(Image.Record.Key') ptr :: next :: unused) in
  {{{ is_pkg_init atomic ∗ owns_write_image addr before }}}
    atomic_node_write addr header.(Image.Node.Records') (WriteRecordPointer (length prefix) ptr)
  {{{ RET #(); owns_write_image addr after ∗
      ⌜recoverable_node_image state header after.(image_records)⌝ }}}.
Proof.
  intros left ptr Hptr Hnil Hnext Hnonnull Hunique Himage before after.
  iIntros (Φ) "Himage HΦ".
  wp_apply (wp_atomic_node_write _ before (WriteRecordPointer (length prefix) ptr) after (* wp_apply instantiates wp_atomic_node_write for the pointer write at the destination slot *)
    ltac:(apply apply_node_write_pointer_at_split) with "Himage").
  iIntros "Himage". iApply "HΦ". iFrame. iPureIntro.
  by apply recoverable_node_image_mask_old_sentinel. (* apply uses recoverable_node_image_mask_old_sentinel, which shows that copying the preceding pointer into the old sentinel masks that slot and leaves the next sentinel in place *)
Qed.

Lemma wp_insert_move_mask addr state header prefix tail sentinel unused key copied_ptr : (* {owned recoverable contents with a copied record and a valid predecessor pointer} atomic mask move {returns ownership with the mask moved and the same old state recoverable} *)
  let left := header.(Image.Node.LeftmostPtr') in
  let ptr := last_pointer left prefix in
  let copied := Image.Record.mk key copied_ptr in
  ptr ≠ null -> copied_ptr ≠ null -> ptr ≠ copied_ptr ->
  sentinel.(Image.Record.Ptr') = null ->
  ~ In null (map Image.Record.Ptr' (prefix ++ copied :: tail)) ->
  NoDup (left :: map Image.Record.Ptr' (prefix ++ copied :: tail)) ->
  recoverable_node_image state header (prefix ++ copied :: copied :: tail ++ sentinel :: unused) ->
  let before := write_image header (prefix ++ copied :: copied :: tail ++ sentinel :: unused) in
  let after := write_image header
    (prefix ++ Image.Record.mk key ptr :: copied :: tail ++ sentinel :: unused) in
  {{{ is_pkg_init atomic ∗ owns_write_image addr before }}}
    atomic_node_write addr header.(Image.Node.Records') (WriteRecordPointer (length prefix) ptr)
  {{{ RET #(); owns_write_image addr after ∗
      ⌜recoverable_node_image state header after.(image_records)⌝ }}}.
Proof.
  intros left ptr copied Hptr Hcopied Hdistinct Hnil Hnonnull Hunique Himage before after.
  iIntros (Φ) "Himage HΦ".
  wp_apply (wp_atomic_node_write _ before (WriteRecordPointer (length prefix) ptr) after (* wp_apply instantiates wp_atomic_node_write for the pointer write at the destination slot *)
    ltac:(apply apply_node_write_pointer_at_split) with "Himage").
  iIntros "Himage". iApply "HΦ". iFrame. iPureIntro.
  by apply recoverable_node_image_move_mask. (* apply uses recoverable_node_image_move_mask, which shows that copying the predecessor pointer over the moved record masks one copy and leaves the old contents recoverable *)
Qed.

Lemma wp_insert_write_masked_key addr old new header prefix suffix ptr old_key key : (* {an owned allowed image whose destination key is masked} atomic masked-key store {returns ownership of the new key image and permits either side of the write} *)
  ptr ≠ null ->
  last_pointer header.(Image.Node.LeftmostPtr') prefix = ptr ->
  let before := masked_key_image header prefix suffix ptr old_key in
  let after := masked_key_image header prefix suffix ptr key in
  insert_image_old_or_new old new before ->
  {{{ is_pkg_init atomic ∗ owns_write_image addr before }}}
    atomic_node_write addr header.(Image.Node.Records') (WriteRecordKey (length prefix) key)
  {{{ RET #(); owns_write_image addr after ∗
      ⌜forall image, image = before \/ image = after -> insert_image_old_or_new old new image⌝ }}}.
Proof.
  intros Hptr Hprev before after Himage.
  apply (wp_atomic_node_write_old_or_new addr old new before (WriteRecordKey (length prefix) key) after). (* apply instantiates wp_atomic_node_write_old_or_new for the key write at the destination slot *)
  - apply apply_node_write_key_at_split. (* apply uses apply_node_write_key_at_split for the key update at the slot after the unchanged prefix *)
  - exact Himage.
  - eapply masked_key_store_crash_images; [exact Hptr | exact Hprev | exact Himage | by right]. (* eapply uses masked_key_store_crash_images, which shows that both sides of a masked-key store represent an allowed abstract state *)
Qed.

Lemma wp_insert_publish addr old new header prefix suffix sentinel unused key ptr : (* {owned masked image with the fresh pointer and legal new contents} atomic publication store {returns ownership of the image representing the new state} *)
  let left := header.(Image.Node.LeftmostPtr') in
  let masked := Image.Record.mk key (last_pointer left prefix) in
  let published := Image.Record.mk key ptr in
  recoverable_node_image old header (prefix ++ masked :: suffix ++ sentinel :: unused) ->
  state_wf new ->
  new.(node_capacity) = old.(node_capacity) ->
  new.(node_valid_pairs) = map record_pair (prefix ++ published :: suffix) ->
  sentinel.(Image.Record.Ptr') = null ->
  ptr ≠ null ->
  ~ In null (map Image.Record.Ptr' (prefix ++ suffix)) ->
  NoDup (left :: map Image.Record.Ptr' (prefix ++ suffix)) ->
  ptr ∉ (left :: map Image.Record.Ptr' (prefix ++ suffix)) ->
  let before := write_image header (prefix ++ masked :: suffix ++ sentinel :: unused) in
  let after := write_image header (prefix ++ published :: suffix ++ sentinel :: unused) in
  {{{ is_pkg_init atomic ∗ owns_write_image addr before }}}
    atomic_node_write addr header.(Image.Node.Records') (WriteRecordPointer (length prefix) ptr)
  {{{ RET #(); owns_write_image addr after ∗
      ⌜recoverable_node_image new header after.(image_records)⌝ }}}.
Proof.
  intros left masked published Himage Hwf Hcap Hnew Hnil Hptr Hnonnull Hunique Hfresh before after.
  iIntros (Φ) "Himage HΦ".
  wp_apply (wp_atomic_node_write _ before (WriteRecordPointer (length prefix) ptr) after (* wp_apply instantiates wp_atomic_node_write for the pointer write at the destination slot *)
    ltac:(apply apply_node_write_pointer_at_split) with "Himage").
  iIntros "Himage". iApply "HΦ". iFrame. iPureIntro.
  by eapply recoverable_node_image_publish. (* eapply uses recoverable_node_image_publish for the change from the old decoded contents to the new pair after publication *)
Qed.

Lemma wp_insert_finish_count addr state header records : (* {owned recoverable contents with the new sentinel in place and count one short} atomic count increment {returns the updated count and an owned clean image} *)
  recoverable_node_image state header records ->
  sint.Z (word.add header.(Image.Node.Cnt') (W64 1)) = Z.of_nat (length state.(node_valid_pairs)) ->
  (exists sentinel, nth_error records (length state.(node_valid_pairs)) = Some sentinel /\
    sentinel.(Image.Record.Ptr') = null) ->
  {{{ is_pkg_init atomic ∗ owns_write_image addr (write_image header records) }}}
    atomic_node_write addr header.(Image.Node.Records') (AddCount (W64 1))
  {{{ RET #(word.add header.(Image.Node.Cnt') (W64 1));
      owns_write_image addr (write_image (add_count header (W64 1)) records) ∗
      ⌜clean_node_image state (add_count header (W64 1)) records⌝ }}}.
Proof.
  intros Himage Hcount Hsentinel. iIntros (Φ) "Himage HΦ".
  wp_apply (wp_atomic_node_write _ (write_image header records) (AddCount (W64 1)) (* wp_apply instantiates wp_atomic_node_write for the count increment *)
    _ eq_refl with "Himage").
  iIntros "Himage". iApply "HΦ". iFrame. iPureIntro.
  by apply clean_node_image_finish_count. (* apply uses clean_node_image_finish_count, which shows that updating the count to match the decoded pairs makes an image clean when its sentinel is in the right slot *)
Qed.

(** the source of each write is read from the actual operands of its
    store expression. For loop sites [index] is the value of [i]. For the
    sentinel copy it is the old count *)
Definition insert_store_event site (image : node_image) index (key : w64) (ptr : loc) : (* compute the modeled write performed at a generated store site from the image and arguments *)
    option node_write :=
  match site with
  | InsertDirection => Some (AddDirection (W64 1))
  | InsertSentinel | InsertLoopCopyPointer =>
      option_map (fun record => WriteRecordPointer (S index) record.(Image.Record.Ptr'))
        (image.(image_records) !! index)
  | InsertLoopCopyKey =>
      option_map (fun record => WriteRecordKey (S index) record.(Image.Record.Key'))
        (image.(image_records) !! index)
  | InsertLoopKey => Some (WriteRecordKey (S index) key)
  | InsertLoopPublish => Some (WriteRecordPointer (S index) ptr)
  | InsertFrontMask => Some (WriteRecordPointer 0 image.(image_node).(Image.Node.LeftmostPtr'))
  | InsertFrontKey => Some (WriteRecordKey 0 key)
  | InsertFrontPublish => Some (WriteRecordPointer 0 ptr)
  | InsertCount => Some (AddCount (W64 1))
  end.

Definition insert_store_bounds site (image : node_image) index (i : w64) : Prop := (* state the index and slice bounds needed to evaluate a given store site safely *)
  let slots := image.(image_node).(Image.Node.Records') in
  let in_bounds := fun n => (Z.of_nat n < sint.Z slots.(slice.len))%Z in
  match site with
  | InsertSentinel =>
      let count := image.(image_node).(Image.Node.Cnt') in
      sint.Z count = Z.of_nat index /\
      sint.Z (word.add count (W64 1)) = Z.of_nat (S index) /\
      in_bounds (S index)
  | InsertLoopCopyPointer | InsertLoopCopyKey | InsertLoopKey | InsertLoopPublish =>
      sint.Z i = Z.of_nat index /\
      sint.Z (word.add i (W64 1)) = Z.of_nat (S index) /\
      in_bounds (S index)
  | InsertFrontMask | InsertFrontKey | InsertFrontPublish => in_bounds 0
  | InsertDirection | InsertCount => True
  end.

Definition insert_store_with_locals site (node_param index_param key_param ptr_param : loc) : expr := (* substitute the parameter locations into the generated store expression *)
  subst "node" (#node_param)%V (subst "i" (#index_param)%V
    (subst "key" (#key_param)%V (subst "ptr" (#ptr_param)%V (insert_store_expr site)))).

Definition insert_store_locals site node_param index_param key_param ptr_param (* describe the local variables and values needed by a given store site *)
    (addr : loc) (i key : w64) (ptr : loc) : iProp Σ :=
  (node_param ↦ addr ∗
    match site with
    | InsertLoopCopyPointer | InsertLoopCopyKey => index_param ↦ i
    | InsertLoopKey => index_param ↦ i ∗ key_param ↦ key
    | InsertLoopPublish => index_param ↦ i ∗ ptr_param ↦ ptr
    | InsertFrontKey => key_param ↦ key
    | InsertFrontPublish => ptr_param ↦ ptr
    | _ => True
    end)%I.

Lemma wp_FASTInsert_store_operands site node_param index_param key_param ptr_param (* {valid store operands, matching modeled event, and ownership of the locals and image} generated store operand evaluation {reaches the resolved atomic call with those resources available} *)
    addr index i key ptr image write (Φ : val -> iProp Σ) :
  insert_store_bounds site image index i ->
  insert_store_event site image index key ptr = Some write ->
  let locals := insert_store_locals site node_param index_param key_param ptr_param addr i key ptr in
  locals ∗ owns_write_image addr image -∗
  (locals ∗ owns_write_image addr image -∗
    WP atomic_node_write addr image.(image_node).(Image.Node.Records') write {{ Φ }}) -∗
  WP insert_store_with_locals site node_param index_param key_param ptr_param {{ Φ }}.
Proof.
  intros Hbounds Hevent locals.
  assert (Hzero : sint.Z (W64 0) = Z.of_nat 0) by reflexivity.
  iIntros "(Hlocals & Himage) Hwrite".
  destruct site; (* destruct specializes the operands and safety conditions to each generated store site *)
    cbn [insert_store_bounds insert_store_event] in Hbounds, Hevent;
    rewrite /insert_store_with_locals /insert_store_expr /insert_masked_key_store /=;
    iDestruct "Hlocals" as "(Hnode & Hlocals)";
    iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  - injection Hevent as <-. wp_auto. (* injection derives equality of the arguments to the matching constructors *)
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /owns_write_image /=.
    by iFrame.
  - destruct Hbounds as (Hindex & Hnext & Hlen).
    destruct (image.(image_records) !! index) as [record|] eqn:Hlookup; last discriminate. (* destruct separates the record returned by lookup from the missing-index case *)
    injection Hevent as <-.
    iEval (unfold owns_records) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([HsourceKey HsourcePtr] & Hput)". (* iDestruct uses big_sepL_lookup_acc for access to one record in the separating conjunction, with a way to rebuild it *)
    iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
    wp_auto.
    rewrite Hnext decide_True; last lia. (* rewrite discharges the generated index or branch check using the established condition *)
    wp_auto.
    rewrite Hindex decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[$HsourceKey $HsourcePtr]") as "Hslots".
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /owns_write_image /owns_node_fields /=.
    by iFrame.
  - destruct Hbounds as (Hindex & Hnext & Hlen).
    destruct (image.(image_records) !! index) as [record|] eqn:Hlookup; last discriminate.
    injection Hevent as <-.
    iEval (unfold owns_records) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([HsourceKey HsourcePtr] & Hput)".
    wp_auto.
    rewrite Hnext decide_True; last lia.
    wp_auto.
    rewrite Hindex decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[$HsourceKey $HsourcePtr]") as "Hslots".
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /owns_write_image /=.
    by iFrame.
  - destruct Hbounds as (Hindex & Hnext & Hlen).
    destruct (image.(image_records) !! index) as [record|] eqn:Hlookup; last discriminate.
    injection Hevent as <-.
    iEval (unfold owns_records) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([HsourceKey HsourcePtr] & Hput)".
    wp_auto.
    rewrite Hnext decide_True; last lia.
    wp_auto.
    rewrite Hindex decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[$HsourceKey $HsourcePtr]") as "Hslots".
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /owns_write_image /=.
    by iFrame.
  - destruct Hbounds as (_ & Hnext & Hlen).
    injection Hevent as <-. iDestruct "Hlocals" as "(Hindex & Hkey)".
    wp_auto.
    rewrite Hnext decide_True; last lia.
    wp_auto.
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /owns_write_image /=.
    by iFrame.
  - destruct Hbounds as (_ & Hnext & Hlen).
    injection Hevent as <-. iDestruct "Hlocals" as "(Hindex & Hptr)".
    wp_auto.
    rewrite Hnext decide_True; last lia.
    wp_auto.
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /owns_write_image /=.
    by iFrame.
  - injection Hevent as <-.
    iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
    wp_auto.
    rewrite Hzero decide_True; last lia.
    wp_auto.
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /owns_write_image /owns_node_fields /=.
    by iFrame.
  - injection Hevent as <-. wp_auto.
    rewrite Hzero decide_True; last lia.
    wp_auto.
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /owns_write_image /=.
    by iFrame.
  - injection Hevent as <-. wp_auto.
    rewrite Hzero decide_True; last lia.
    wp_auto.
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /owns_write_image /=.
    by iFrame.
  - injection Hevent as <-. wp_auto.
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /owns_write_image /=.
    by iFrame.
Qed.

(** each local write triple applies to the corresponding expression extracted from [FASTInsert] *)
Lemma wp_FASTInsert_store site node_param index_param key_param ptr_param addr (* {valid store operands, matching modeled event, and a contract for the atomic call} generated insert store {returns the atomic result with the specified postcondition and the locals} *)
    index i key ptr image write (result : val) (Q : iProp Σ) :
  insert_store_bounds site image index i ->
  insert_store_event site image index key ptr = Some write ->
  ({{{ is_pkg_init atomic ∗ owns_write_image addr image }}}
    atomic_node_write addr image.(image_node).(Image.Node.Records') write
   {{{ RET result; Q }}}) ->
  let locals := insert_store_locals site node_param index_param key_param ptr_param addr i key ptr in
  {{{ is_pkg_init atomic ∗ locals ∗ owns_write_image addr image }}}
    insert_store_with_locals site node_param index_param key_param ptr_param
  {{{ RET result; locals ∗ Q }}}.
Proof.
  intros Hbounds Hevent Hatomic locals.
  iIntros (Φ) "(#Hinit & Hlocals & Himage) HΦ".
  iApply (wp_FASTInsert_store_operands _ _ _ _ _ _ _ _ _ _ _ _ _ Hbounds Hevent (* iApply uses wp_FASTInsert_store_operands for operand evaluation before the remaining atomic call *)
    with "[$Hlocals $Himage]").
  iIntros "[Hlocals Himage]".
  wp_apply (Hatomic with "[$Hinit $Himage]").
  iIntros "HQ". iApply "HΦ". by iFrame.
Qed.

Lemma wp_FASTInsert_store_old_or_new site node_param index_param key_param ptr_param addr (* {valid store operands and an allowed modeled before-image and after-image} generated insert store {returns ownership of the after-image and the old-or-new property for both candidates} *)
    index i key ptr old new before write after :
  insert_store_bounds site before index i ->
  insert_store_event site before index key ptr = Some write ->
  apply_node_write before write = Some after ->
  insert_image_old_or_new old new before ->
  insert_image_old_or_new old new after ->
  let locals := insert_store_locals site node_param index_param key_param ptr_param addr i key ptr in
  {{{ is_pkg_init atomic ∗ locals ∗ owns_write_image addr before }}}
    insert_store_with_locals site node_param index_param key_param ptr_param
  {{{ RET atomic_node_write_result before write; locals ∗ owns_write_image addr after ∗
      ⌜forall image, image = before \/ image = after -> insert_image_old_or_new old new image⌝ }}}.
Proof.
  intros Hbounds Hevent Hwrite Hbefore Hafter locals.
  apply (wp_FASTInsert_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hbounds Hevent). (* apply uses wp_FASTInsert_store for the generated store wrapper, using a separate contract for the resolved atomic call *)
  by apply (wp_atomic_node_write_old_or_new _ old new). (* apply uses wp_atomic_node_write_old_or_new for the atomic contract for writes whose two endpoints satisfy the image invariant *)
Qed.

Section GeneratedInsertStores. (* prove the image guarantees for the individual generated store sites *)
Context (node_param index_param key_param ptr_param addr : loc) (* fix the local variable locations, node address, and input values for these store rules *)
        (i key : w64) (ptr : loc).

Local Notation store_code site := (insert_store_with_locals site node_param index_param key_param ptr_param). (* use a shorter name for a generated store with the current parameter locations substituted *)
Local Notation store_locals site := (insert_store_locals site node_param index_param key_param ptr_param addr i key ptr). (* use a shorter name for the locals owned at the current store site *)

Lemma wp_FASTInsert_add_direction state header records : (* {owned recoverable contents and initialized locals and atomic package} generated direction update {returns the incremented flag and the same recoverable contents} *)
  recoverable_node_image state header records ->
  {{{ is_pkg_init atomic ∗ store_locals InsertDirection ∗ owns_write_image addr (write_image header records) }}}
    store_code InsertDirection
  {{{ RET #(word.add header.(Image.Node.SearchDirFlag') (W64 1));
      store_locals InsertDirection ∗
      owns_write_image addr (write_image (add_direction header (W64 1)) records) ∗
      ⌜recoverable_node_image state (add_direction header (W64 1)) records⌝ }}}.
Proof.
  intros Himage.
  apply (wp_FASTInsert_store InsertDirection _ _ _ _ _ 0 i key ptr _ (* apply uses wp_FASTInsert_store for the generated store wrapper, using a separate contract for the resolved atomic call *)
    (AddDirection (W64 1))); [exact I | reflexivity |].
  by apply wp_insert_add_direction. (* apply uses wp_insert_add_direction, which shows that incrementing the direction flag leaves the same state recoverable *)
Qed.

Lemma wp_FASTInsert_prepare_sentinel state header entries sentinel spare unused : (* {owned old image and a valid index for the spare slot after the sentinel} generated sentinel preparation {clears the spare pointer and returns ownership with the old contents recoverable} *)
  sentinel.(Image.Record.Ptr') = null ->
  ~ In null (map Image.Record.Ptr' entries) ->
  NoDup (header.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' entries) ->
  recoverable_node_image state header (entries ++ sentinel :: spare :: unused) ->
  let before := write_image header (entries ++ sentinel :: spare :: unused) in
  let after := write_image header
    (entries ++ sentinel :: Image.Record.mk spare.(Image.Record.Key') null :: unused) in
  insert_store_bounds InsertSentinel before (length entries) i ->
  {{{ is_pkg_init atomic ∗ store_locals InsertSentinel ∗ owns_write_image addr before }}}
    store_code InsertSentinel
  {{{ RET #(); store_locals InsertSentinel ∗ owns_write_image addr after ∗
      ⌜recoverable_node_image state header after.(image_records)⌝ }}}.
Proof.
  intros Hnil Hnonnull Hunique Himage before after Hbounds.
  apply (wp_FASTInsert_store InsertSentinel _ _ _ _ _ (length entries) i key ptr before (* apply uses wp_FASTInsert_store for the generated store wrapper, using a separate contract for the resolved atomic call *)
    (WriteRecordPointer (length entries + 1) null)); [exact Hbounds | |].
  - cbn [insert_store_event before write_image image_records].
    rewrite list_lookup_middle; last reflexivity. (* rewrite uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
    replace (length entries + 1)%nat with (S (length entries)) by lia.
    by rewrite /= Hnil.
  - by apply wp_insert_prepare_sentinel. (* apply uses wp_insert_prepare_sentinel, which shows that writing a nil pointer to the spare slot prepares the next sentinel without changing the represented state *)
Qed.

(** the pointer copy at the original sentinel uses this rule. It also
    covers the front marker write for an empty node *)
Lemma wp_FASTInsert_mask_old_sentinel site index state header prefix sentinel next unused : (* {owned old image with two nil sentinels, a non-nil predecessor, and the matching store event} generated sentinel mask store {returns the image with the old sentinel masked and the old contents recoverable} *)
  let left := header.(Image.Node.LeftmostPtr') in
  let predecessor := last_pointer left prefix in
  predecessor ≠ null ->
  sentinel.(Image.Record.Ptr') = null ->
  next.(Image.Record.Ptr') = null ->
  ~ In null (map Image.Record.Ptr' prefix) ->
  NoDup (left :: map Image.Record.Ptr' prefix) ->
  recoverable_node_image state header (prefix ++ sentinel :: next :: unused) ->
  let before := write_image header (prefix ++ sentinel :: next :: unused) in
  let after := write_image header
    (prefix ++ Image.Record.mk sentinel.(Image.Record.Key') predecessor :: next :: unused) in
  insert_store_bounds site before index i ->
  insert_store_event site before index key ptr = Some (WriteRecordPointer (length prefix) predecessor) ->
  {{{ is_pkg_init atomic ∗ store_locals site ∗ owns_write_image addr before }}}
    store_code site
  {{{ RET #(); store_locals site ∗ owns_write_image addr after ∗
      ⌜recoverable_node_image state header after.(image_records)⌝ }}}.
Proof.
  intros left predecessor Hptr Hnil Hnext Hnonnull Hunique Himage before after Hbounds Hevent.
  apply (wp_FASTInsert_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hbounds Hevent). (* apply uses wp_FASTInsert_store for the generated store wrapper, using a separate contract for the resolved atomic call *)
  by apply wp_insert_mask_old_sentinel. (* apply uses wp_insert_mask_old_sentinel, which shows that writing the preceding pointer into the old sentinel masks it while preserving the old contents *)
Qed.

Lemma wp_FASTInsert_move_mask site index state header prefix tail sentinel unused copied_key copied_ptr : (* {owned recoverable image and a valid modeled pointer copy into the mask destination} generated mask move {returns ownership of the moved-mask image for the same abstract state} *)
  let left := header.(Image.Node.LeftmostPtr') in
  let predecessor := last_pointer left prefix in
  let copied := Image.Record.mk copied_key copied_ptr in
  predecessor ≠ null -> copied_ptr ≠ null -> predecessor ≠ copied_ptr ->
  sentinel.(Image.Record.Ptr') = null ->
  ~ In null (map Image.Record.Ptr' (prefix ++ copied :: tail)) ->
  NoDup (left :: map Image.Record.Ptr' (prefix ++ copied :: tail)) ->
  recoverable_node_image state header (prefix ++ copied :: copied :: tail ++ sentinel :: unused) ->
  let before := write_image header (prefix ++ copied :: copied :: tail ++ sentinel :: unused) in
  let after := write_image header
    (prefix ++ Image.Record.mk copied_key predecessor :: copied :: tail ++ sentinel :: unused) in
  insert_store_bounds site before index i ->
  insert_store_event site before index key ptr = Some (WriteRecordPointer (length prefix) predecessor) ->
  {{{ is_pkg_init atomic ∗ store_locals site ∗ owns_write_image addr before }}}
    store_code site
  {{{ RET #(); store_locals site ∗ owns_write_image addr after ∗
      ⌜recoverable_node_image state header after.(image_records)⌝ }}}.
Proof.
  intros left predecessor copied Hptr Hcopied Hdistinct Hnil Hnonnull Hunique Himage before after Hbounds Hevent.
  apply (wp_FASTInsert_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hbounds Hevent). (* apply uses wp_FASTInsert_store for the generated store wrapper, using a separate contract for the resolved atomic call *)
  by apply wp_insert_move_mask. (* apply uses wp_insert_move_mask, which shows that moving the mask by copying a pointer preserves the represented contents *)
Qed.

Lemma wp_FASTInsert_write_masked_key site index old new header prefix suffix masked_ptr old_key written_key : (* {owned old-or-new image with a masked destination, valid bounds, and the matching key-store event} generated masked-key store {returns the updated image and admits both sides of that write as old or new} *)
  masked_ptr ≠ null ->
  last_pointer header.(Image.Node.LeftmostPtr') prefix = masked_ptr ->
  let before := masked_key_image header prefix suffix masked_ptr old_key in
  let after := masked_key_image header prefix suffix masked_ptr written_key in
  insert_image_old_or_new old new before ->
  insert_store_bounds site before index i ->
  insert_store_event site before index key ptr = Some (WriteRecordKey (length prefix) written_key) ->
  {{{ is_pkg_init atomic ∗ store_locals site ∗ owns_write_image addr before }}}
    store_code site
  {{{ RET #(); store_locals site ∗ owns_write_image addr after ∗
      ⌜forall image, image = before \/ image = after -> insert_image_old_or_new old new image⌝ }}}.
Proof.
  intros Hptr Hprev before after Himage Hbounds Hevent.
  apply (wp_FASTInsert_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hbounds Hevent). (* apply uses wp_FASTInsert_store for the generated store wrapper, using a separate contract for the resolved atomic call *)
  by apply wp_insert_write_masked_key. (* apply uses wp_insert_write_masked_key, which shows that writing a new key under the mask preserves the old-or-new image property *)
Qed.

Lemma wp_FASTInsert_publish site index old new header prefix suffix sentinel unused : (* {owned masked slot, valid publication operands, and a fresh pointer for the specified new pairs} generated publication store {returns ownership of the recoverable new image} *)
  let left := header.(Image.Node.LeftmostPtr') in
  let masked := Image.Record.mk key (last_pointer left prefix) in
  let published := Image.Record.mk key ptr in
  recoverable_node_image old header (prefix ++ masked :: suffix ++ sentinel :: unused) ->
  state_wf new ->
  new.(node_capacity) = old.(node_capacity) ->
  new.(node_valid_pairs) = map record_pair (prefix ++ published :: suffix) ->
  sentinel.(Image.Record.Ptr') = null ->
  ptr ≠ null ->
  ~ In null (map Image.Record.Ptr' (prefix ++ suffix)) ->
  NoDup (left :: map Image.Record.Ptr' (prefix ++ suffix)) ->
  ptr ∉ (left :: map Image.Record.Ptr' (prefix ++ suffix)) ->
  let before := write_image header (prefix ++ masked :: suffix ++ sentinel :: unused) in
  let after := write_image header (prefix ++ published :: suffix ++ sentinel :: unused) in
  insert_store_bounds site before index i ->
  insert_store_event site before index key ptr = Some (WriteRecordPointer (length prefix) ptr) ->
  {{{ is_pkg_init atomic ∗ store_locals site ∗ owns_write_image addr before }}}
    store_code site
  {{{ RET #(); store_locals site ∗ owns_write_image addr after ∗
      ⌜recoverable_node_image new header after.(image_records)⌝ }}}.
Proof.
  intros left masked published Himage Hwf Hcap Hnew Hnil Hptr Hnonnull Hunique Hfresh before after Hbounds Hevent.
  apply (wp_FASTInsert_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hbounds Hevent). (* apply uses wp_FASTInsert_store for the generated store wrapper, using a separate contract for the resolved atomic call *)
  by eapply wp_insert_publish. (* eapply uses wp_insert_publish, which shows that writing the new pointer unmasks the new pair and makes the new state recoverable *)
Qed.

Lemma wp_FASTInsert_finish_count state header records : (* {owned published image with the right sentinel and count one short} generated count update {returns the incremented count and ownership of a clean image} *)
  recoverable_node_image state header records ->
  sint.Z (word.add header.(Image.Node.Cnt') (W64 1)) = Z.of_nat (length state.(node_valid_pairs)) ->
  (exists sentinel, nth_error records (length state.(node_valid_pairs)) = Some sentinel /\
    sentinel.(Image.Record.Ptr') = null) ->
  {{{ is_pkg_init atomic ∗ store_locals InsertCount ∗ owns_write_image addr (write_image header records) }}}
    store_code InsertCount
  {{{ RET #(word.add header.(Image.Node.Cnt') (W64 1));
      store_locals InsertCount ∗ owns_write_image addr (write_image (add_count header (W64 1)) records) ∗
      ⌜clean_node_image state (add_count header (W64 1)) records⌝ }}}.
Proof.
  intros Himage Hcount Hsentinel.
  apply (wp_FASTInsert_store InsertCount _ _ _ _ _ 0 i key ptr _ (* apply uses wp_FASTInsert_store for the generated store wrapper, using a separate contract for the resolved atomic call *)
    (AddCount (W64 1))); [exact I | reflexivity |].
  by apply wp_insert_finish_count. (* apply uses wp_insert_finish_count, which shows that incrementing the count after publication restores a clean image *)
Qed.

End GeneratedInsertStores.

(** the generated operand code reduces to a single atomic call. The caller
    supplies the WP for that call and can frame the local variables and the
    slice descriptor through it *)
Local Lemma wp_insert_masked_key_operands node_param index_param key_param addr (* {the loop index plus one is in bounds and the node, key, index, and slice fields are owned} masked-key operand evaluation {computes the destination address and key for the atomic call with the locals available} *)
    (index key : w64) slots offset (Φ : val -> iProp Σ) :
  sint.Z (word.add index (W64 1)) = Z.of_nat offset ->
  (Z.of_nat offset < sint.Z slots.(slice.len))%Z ->
  node_param ↦ addr -∗ index_param ↦ index -∗ key_param ↦ key -∗
  addr.[AtomicFast.Node.t, "Records"] ↦ slots -∗
  (node_param ↦ addr -∗ index_param ↦ index -∗ key_param ↦ key -∗
    addr.[AtomicFast.Node.t, "Records"] ↦ slots -∗
    WP @! atomic.StoreUint64
      #((slice_index_ref AtomicFast.Record.t (Z.of_nat offset) slots).[AtomicFast.Record.t, "Key"])
      #key {{ Φ }}) -∗
  WP subst "node" (#node_param)%V
    (subst "i" (#index_param)%V (subst "key" (#key_param)%V insert_masked_key_store))
    {{ Φ }}.
Proof.
  intros Hindex Hlen.
  iIntros "Hnode Hindex Hkey Hrecords Hstore".
  rewrite /insert_masked_key_store /=.
  wp_auto.
  rewrite Hindex decide_True; last lia. (* rewrite discharges the generated index or branch check using the established condition *)
  wp_pures.
  wp_auto.
  iApply ("Hstore" with "Hnode Hindex Hkey Hrecords").
Qed.

Lemma wp_FASTInsert_masked_key_store node_param index_param key_param addr (* {owned allowed image, a masked key, and a valid destination index} generated loop key store {returns ownership of the updated masked image and the old-or-new guarantee} *)
    (index : w64) key before after header prefix suffix ptr old_key :
  let slots := header.(Image.Node.Records') in
  sint.Z (word.add index (W64 1)) = Z.of_nat (length prefix) ->
  sint.Z slots.(slice.len) = Z.of_nat (length prefix + S (length suffix)) ->
  ptr ≠ null ->
  fold_left (fun _ record => record.(Image.Record.Ptr')) prefix
    header.(Image.Node.LeftmostPtr') = ptr ->
  insert_image_old_or_new before after (masked_key_image header prefix suffix ptr old_key) ->
  {{{ is_pkg_init atomic ∗ node_param ↦ addr ∗ index_param ↦ index ∗ key_param ↦ key ∗
      addr.[AtomicFast.Node.t, "Records"] ↦ slots ∗ owns_node_fields addr header ∗
      owns_records slots (prefix ++ Image.Record.mk old_key ptr :: suffix) }}}
    subst "node" (#node_param)%V
      (subst "i" (#index_param)%V (subst "key" (#key_param)%V insert_masked_key_store))
  {{{ RET #(); node_param ↦ addr ∗ index_param ↦ index ∗ key_param ↦ key ∗
      addr.[AtomicFast.Node.t, "Records"] ↦ slots ∗ owns_node_fields addr header ∗
      owns_records slots (prefix ++ Image.Record.mk key ptr :: suffix) ∗
      ⌜forall image,
        image = masked_key_image header prefix suffix ptr old_key \/
        image = masked_key_image header prefix suffix ptr key ->
        insert_image_old_or_new before after image⌝ }}}.
Proof.
  intros slots Hindex Hlength Hptr Hmask Hsafe.
  assert (Z.of_nat (length prefix) < sint.Z slots.(slice.len))%Z as Hlen by lia.
  iIntros (Φ) "(#Hinit & Hnode & Hindex & Hkey_param & Hrecords & Hfields & Hslots) HΦ".
  iApply (wp_insert_masked_key_operands _ _ _ _ _ _ _ _ _ Hindex Hlen (* iApply uses wp_insert_masked_key_operands for evaluation of the key and slot address before the masked-key store *)
    with "Hnode Hindex Hkey_param Hrecords").
  iIntros "Hnode Hindex Hkey_param Hrecords".
  iAssert (owns_write_image addr (masked_key_image header prefix suffix ptr old_key)) (* iAssert packages ownership of the individual header and record fields into the image resource *)
    with "[Hrecords Hfields Hslots]" as "Himage".
  { rewrite /owns_write_image /=. iFrame. }
  wp_apply (wp_insert_write_masked_key _ _ _ _ _ _ _ _ _ Hptr Hmask Hsafe (* wp_apply uses wp_insert_write_masked_key, which shows that writing a new key under the mask preserves the old-or-new image property *)
    with "[$Hinit $Himage]").
  iIntros "(Himage & %Hsafe_images)".
  iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  iApply "HΦ". by iFrame.
Qed.

(** at this point in the insertion loop the preceding pointer masks
    the destination key. The current key can vary while the pointer
    layout stays fixed *)
Definition masked_key_store_inv (N : namespace) before after header prefix suffix ptr : iProp Σ := (* keep the current masked key and its record ownership in an invariant that enforces old-or-new contents *)
  inv N (∃ current_key,
    owns_records header.(Image.Node.Records') (prefix ++ Image.Record.mk current_key ptr :: suffix) ∗
    ⌜insert_image_old_or_new before after
        (masked_key_image header prefix suffix ptr current_key)⌝)%I.

Lemma wp_FASTInsert_masked_key_store_inv N node_param index_param key_param addr (* {a masked-key invariant, valid bounds, and ownership of the operand resources} generated loop key store under the invariant {restores the invariant with the new key and returns the operand resources} *)
    (index key : w64) before after header prefix suffix ptr :
  let slots := header.(Image.Node.Records') in
  sint.Z (word.add index (W64 1)) = Z.of_nat (length prefix) ->
  sint.Z slots.(slice.len) = Z.of_nat (length prefix + S (length suffix)) ->
  ptr ≠ null ->
  fold_left (fun _ record => record.(Image.Record.Ptr')) prefix
    header.(Image.Node.LeftmostPtr') = ptr ->
  {{{ is_pkg_init atomic ∗ node_param ↦ addr ∗ index_param ↦ index ∗ key_param ↦ key ∗
      addr.[AtomicFast.Node.t, "Records"] ↦ slots ∗ owns_node_fields addr header ∗
      masked_key_store_inv N before after header prefix suffix ptr }}}
    subst "node" (#node_param)%V
      (subst "i" (#index_param)%V (subst "key" (#key_param)%V insert_masked_key_store))
  {{{ RET #(); node_param ↦ addr ∗ index_param ↦ index ∗ key_param ↦ key ∗
      addr.[AtomicFast.Node.t, "Records"] ↦ slots ∗ owns_node_fields addr header ∗
      ∃ old_key, ⌜forall image,
        image = masked_key_image header prefix suffix ptr old_key \/
        image = masked_key_image header prefix suffix ptr key ->
        insert_image_old_or_new before after image⌝ }}}.
Proof.
  intros slots Hindex Hlength Hptr Hmask.
  assert (Z.of_nat (length prefix) < sint.Z slots.(slice.len))%Z as Hlen by lia.
  iIntros (Φ) "(#Hinit & Hnode & Hindex & Hkey_param & Hrecords & Hfields & #Hinv) HΦ".
  iApply (wp_insert_masked_key_operands _ _ _ _ _ _ _ _ _ Hindex Hlen (* iApply uses wp_insert_masked_key_operands for evaluation of the key and slot address before the masked-key store *)
    with "Hnode Hindex Hkey_param Hrecords").
  iIntros "Hnode Hindex Hkey_param Hrecords".
  wp_apply wp_StoreUint64. (* wp_apply uses wp_StoreUint64 for the atomic key store, returning ownership with the replacement value *)
  iInv "Hinv" as ">(%old_key & Hslots & %Hsafe)" "Hclose". (* iInv opens the masked-key invariant at the store, exposing the current key and ownership of its slots *)
  assert ((prefix ++ Image.Record.mk old_key ptr :: suffix) !! length prefix =
      Some (Image.Record.mk old_key ptr)) as Hlookup.
  { rewrite lookup_app_r; last lia. by rewrite Nat.sub_diag. }
  iEval (unfold owns_records) in "Hslots".
  iDestruct (big_sepL_insert_acc _ _ _ _ Hlookup with "Hslots") as "([Hkey Hptr] & Hput)". (* iDestruct uses big_sepL_insert_acc for access to the target record and a way to rebuild ownership after replacing it *)
  iApply fupd_mask_intro; first set_solver. (* iApply uses fupd_mask_intro for the mask change required by the atomic rule, with a token to restore the mask *)
  iIntros "Hmask_upd". iNext. iExists old_key. iFrame "Hkey".
  iIntros "Hkey". iMod "Hmask_upd" as "_".
  pose proof (masked_key_store_crash_images _ _ _ _ _ _ _ key Hptr Hmask Hsafe) as Hcrash.
  iMod ("Hclose" with "[Hput Hkey Hptr]") as "_". (* iMod restores the invariant through its closing continuation *)
  {
    iNext. iExists key. iSplit; last (iPureIntro; apply Hcrash; by right).
    iSpecialize ("Hput" $! (Image.Record.mk key ptr) with "[$Hkey $Hptr]").
    iEval (rewrite insert_app_r_alt; last lia) in "Hput".
    iEval (rewrite Nat.sub_diag) in "Hput". iExact "Hput".
  }
  iModIntro. iApply "HΦ". iFrame "Hnode Hindex Hkey_param Hrecords Hfields".
  iExists old_key. done.
Qed.

End MaskedKeyStore.

From New.proof.sync_proof Require Import mutex. (* use the proof rules for the Go mutex *)
Module GoSync := New.code.sync.sync. (* use the Go mutex model and its proof rules *)

Local Lemma clean_entry_decoder_length left entries sentinel unused : (* {non-nil entry pointers followed by a nil sentinel} decoder length {at most one pair per entry is decoded, and equality rules out adjacent equal pointers} *)
  sentinel.(Image.Record.Ptr') = null ->
  ~ In null (map Image.Record.Ptr' entries) ->
  let decoded := length (valid_pairs left (entries ++ sentinel :: unused)) in
  (decoded <= length entries)%nat /\
  (decoded = length entries ->
    forall prefix ptr suffix,
      left :: map Image.Record.Ptr' entries ≠ prefix ++ ptr :: ptr :: suffix).
Proof.
  intros Hsentinel. revert left.
  induction entries as [|record entries IH]; intros left Hnonnull; cbv zeta. (* induction bounds the number of decoded entries and tracks where equal adjacent pointers would reduce it *)
  - rewrite (valid_pairs_nil_right_pointer _ _ _ Hsentinel). split; first done. (* rewrite uses valid_pairs_nil_right_pointer for the decoder stopping rule at a nil right pointer *)
    intros _ prefix ptr suffix Heq.
    apply (f_equal (@length loc)) in Heq. rewrite length_app /= in Heq. lia.
  - cbn [app List.map In] in Hnonnull |- *.
    assert (Hptr : record.(Image.Record.Ptr') ≠ null) by naive_solver.
    destruct (IH record.(Image.Record.Ptr') ltac:(naive_solver)) as [Hbound Hunique].
    destruct (decide (left = record.(Image.Record.Ptr'))) as [Heq | Hneq]. (* destruct takes the two cases of the tested proposition and records their hypotheses *)
    + rewrite (valid_pairs_equal_pointers _ _ _ Hptr Heq). simpl. lia. (* rewrite uses valid_pairs_equal_pointers for the decoder rule that skips a record masked by equal pointers *)
    + rewrite (valid_pairs_different_pointers _ _ _ Hptr Hneq). simpl. (* rewrite uses valid_pairs_different_pointers for the decoder rule that retains a visible record *)
      split; first lia.
      intros Hlength [|p prefix] ptr suffix Hsplit.
      * simpl in Hsplit. congruence.
      * apply (Hunique ltac:(lia) prefix ptr suffix).
        cbn [app] in Hsplit. by injection Hsplit.
Qed.

Local Lemma clean_entry_layout state header records : (* {a clean image for the abstract state} clean-entry layout {the record list splits into the counted distinct entries, a nil sentinel, and unused slots} *)
  clean_node_image state header records ->
  exists entries sentinel unused,
    records = entries ++ sentinel :: unused /\
    length entries = length state.(node_valid_pairs) /\
    sentinel.(Image.Record.Ptr') = null /\
    ~ In null (map Image.Record.Ptr' entries) /\
    NoDup (header.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' entries).
Proof.
  intros ((Hw & Hsibling & Hcapacity & Hlength & Hdecode &
    entries & sentinel & unused & -> & Hnil & Hnonnull & Hshape) & Hcount &
    counted & Hlookup & Hcounted).
  destruct (clean_entry_decoder_length header.(Image.Node.LeftmostPtr') entries sentinel unused Hnil Hnonnull)
    as [Hbound Hunique].
  rewrite Hdecode in Hbound, Hunique.
  assert (Hentries : length entries = length state.(node_valid_pairs)).
  {
    destruct (le_lt_dec (length entries) (length state.(node_valid_pairs))); first lia.
    rewrite nth_error_app1 in Hlookup; last lia. (* rewrite takes the indexed record from the entries before the sentinel, which contradicts its nil pointer *)
    apply nth_error_In in Hlookup. apply (in_map Image.Record.Ptr') in Hlookup.
    rewrite Hcounted in Hlookup. contradiction.
  }
  exists entries, sentinel, unused.
  do 4 (split; first assumption || reflexivity).
  destruct Hshape as [Hshape | (prefix & ptr & suffix & Hsplit & Hshape)]; first exact Hshape.
  exfalso. exact (Hunique (eq_sym Hentries) prefix ptr suffix Hsplit).
Qed.

Local Lemma prepare_insert_has_spare state header entries sentinel unused : (* {a recoverable image whose entries match the abstract count and leave room} spare-slot check {the unused suffix contains a slot after the sentinel} *)
  recoverable_node_image state header (entries ++ sentinel :: unused) ->
  length entries = length state.(node_valid_pairs) ->
  (length state.(node_valid_pairs) < state.(node_capacity))%nat ->
  exists spare rest, unused = spare :: rest.
Proof.
  intros (_ & _ & _ & Hsize & _) Hentries Hroom.
  destruct unused as [|spare rest]; [|by eauto]. (* destruct rules out an empty spare region using the image length and remaining capacity *)
  rewrite length_app /= in Hsize. lia.
Qed.

Section InsertEntry. (* prove the initial part of insertion through the capacity check and sentinel preparation *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations and the Go mutex package used by this section *)
        {atomic_sem : atomic.Assumptions} {sync_sem : GoSync.Assumptions}.
Collection EntrySemantics := sem + fast_sem + atomic_sem + sync_sem. (* group the Go, FAST, atomic operation and mutex assumptions for this section *)
Local Set Default Proof Using "EntrySemantics". (* use the named assumptions as the default for proofs in this section *)

(** the Go mutex protects a clean node between calls. At acquisition the
    abstract state is chosen from the current contents of the node *)
Definition insert_entry_image addr (state : State) (image : node_image) : Prop := (* describe a clean image at the target address with a non-nil marker and matching slice length *)
  state.(node_addr) = addr /\
  clean_node_image state image.(image_node) image.(image_records) /\
  image.(image_node).(Image.Node.LeftmostPtr') ≠ null /\
  sint.Z image.(image_node).(Image.Node.Records').(slice.len) =
    Z.of_nat (length image.(image_records)).

Definition insert_mutex_body addr : iProp Σ := (* the mutex protects an owned image that is ready for insertion *)
  (∃ state image, ⌜insert_entry_image addr state image⌝ ∗ owns_write_image addr image)%I.

Definition insert_mutex addr : iProp Σ := (* connect the node's Go mutex to the image it protects *)
  is_Mutex addr.[AtomicFast.Node.t, "Lock"] (insert_mutex_body addr).

Local Definition insert_remainder : expr := (* extract the part of the generated call that starts by creating the inserted flag *)
  ltac:(let body := eval unfold AtomicFast.FASTInsertⁱᵐᵖˡ in AtomicFast.FASTInsertⁱᵐᵖˡ in
    lazymatch body with
    | context[App (Rec BAnon (BNamed "inserted") ?rest) ?init] =>
        exact (App (Rec BAnon (BNamed "inserted") rest) init)
    end).

Definition FASTInsert_loop_entry (node_param key_param ptr_param : loc) : expr := (* instantiate the generated remainder with the current node, key, and pointer parameter locations *)
  (exception_do (subst "node" (#node_param)%V
    (subst "key" (#key_param)%V (subst "ptr" (#ptr_param)%V insert_remainder))))%E.

(** the original entries and both sentinel pointers are available when
    control reaches the loop setup in the branch with room *)
Definition insert_ready (state : State) header entries sentinel next unused : Prop := (* describe the layout that is ready for the loop, including the existing sentinel and the next nil slot *)
  recoverable_node_image state header (entries ++ sentinel :: next :: unused) /\
  (length entries < state.(node_capacity))%nat /\
  length entries = length state.(node_valid_pairs) /\
  sint.Z header.(Image.Node.Cnt') = Z.of_nat (length entries) /\
  sentinel.(Image.Record.Ptr') = null /\ next.(Image.Record.Ptr') = null /\
  ~ In null (map Image.Record.Ptr' entries) /\
  NoDup (header.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' entries) /\
  header.(Image.Node.LeftmostPtr') ≠ null /\
  sint.Z header.(Image.Node.Records').(slice.len) =
    Z.of_nat (length (entries ++ sentinel :: next :: unused)).

Local Lemma wp_insert_fence : (* {no additional heap resources} mfenceIfNotTSO {returns unit} *)
  {{{ True }}}
    @! AtomicFast.mfenceIfNotTSO #()
  {{{ RET #(); True }}}.
Proof. wp_start. try wp_auto. by iApply "HΦ". Qed. (* wp_start and wp_auto reduce the modeled fence to its unit return *)

Local Lemma wp_insert_flush (record : loc) : (* {no additional heap resources} clflushWithMfence {returns unit} *)
  {{{ True }}}
    @! AtomicFast.clflushWithMfence #record
  {{{ RET #(); True }}}.
Proof. wp_start. try wp_auto. by iApply "HΦ". Qed. (* wp_start and wp_auto reduce the modeled flush to its unit return *)

Local Lemma wp_insert_cacheline_boundary (index : w64) : (* {a record index} recordAtCachelineBoundary {returns a Boolean} *)
  {{{ True }}}
    @! AtomicFast.recordAtCachelineBoundary #index
  {{{ (boundary : bool), RET #boundary; True }}}.
Proof.
  wp_start. wp_auto. (* wp_start enters the generated Go body and exposes its initial proof state *)
  iApply ("HΦ" $! (bool_decide (word.mods index (W64 4) = W64 0))). (* iApply supplies the Boolean result of the word remainder test to the postcondition *)
  done.
Qed.

(** the entry contract covers both capacity branches of the generated call. The full branch
    restores the clean image to the mutex before returning false. The branch
    with room supplies the prepared image and the lock token to a WP for
    the generated remainder, beginning with the loop's local setup *)
Lemma wp_FASTInsert_entry addr (key : w64) (ptr : loc) (Φ : val -> iProp Σ) : (* {initialized packages, an insert mutex, and continuations for a full or prepared node} FASTInsert entry {returns false through the full-node continuation or starts the loop from a prepared image with the lock held} *)
  is_pkg_init atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗ insert_mutex addr -∗
  (∀ old image,
    ⌜insert_entry_image addr old image ∧ length old.(node_valid_pairs) = old.(node_capacity)⌝ -∗
    Φ #false) -∗
  (∀ (node_param key_param ptr_param : loc) old header entries sentinel next unused,
    ⌜old.(node_addr) = addr ∧ insert_ready old header entries sentinel next unused⌝ -∗
    own_Mutex addr.[AtomicFast.Node.t, "Lock"] -∗
    node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr -∗
    owns_write_image addr (write_image header (entries ++ sentinel :: next :: unused)) -∗
    WP FASTInsert_loop_entry node_param key_param ptr_param {{ Φ }}) -∗
  WP @! AtomicFast.FASTInsert #addr #key #ptr {{ Φ }}.
Proof.
  iIntros "( #Hatomic & #Hsync & #Hmutex) Hfull Hloop".
  wp_func_call. wp_call. wp_auto.
  iEval (unfold insert_mutex) in "Hmutex".
  wp_apply (wp_Mutex__Lock with "[$Hsync $Hmutex]") as "(Hlocked & Hentry)". (* wp_apply uses wp_Mutex__Lock for mutex acquisition, obtaining the lock token and the resources it protects *)
  iDestruct "Hentry" as (old [header records]) "(%Hentry & Himage)".
  destruct Hentry as (Haddr & Hclean & Hmarker & Hslice).
  cbn [image_node image_records] in Hclean, Hmarker, Hslice.
  pose proof Hclean as ((Hwf & Hsibling & Hcapacity & Hlength & _) & Hcount & _).
  pose proof Hwf as (_ & Hcapbounds & Hused & _).
  iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
  rewrite Hsibling.
  wp_auto.
  destruct (bool_decide_reflect (* destruct turns the generated Boolean branch test into pure hypotheses for its two outcomes *)
    (sint.Z header.(Image.Node.Cnt') < sint.Z header.(Image.Node.NodeCapacity'))%Z)
    as [Hroom | Hfullcount].
  - wp_pure.
    wp_bind (if: Convert go.untyped_bool go.bool _ then _ else _)%E. (* wp_bind isolates the generated conditional before the next insert step so the surrounding code can be handled afterward *)
    set (at_join := (λ result : val, ⌜result = execute_val⌝ ∗ node_ptr ↦ addr ∗
      ∃ updated, ⌜updated = header ∨ updated = add_direction header (W64 1)⌝ ∗
      owns_write_image addr (write_image updated records))%I).
    iApply (wp_wand _ _ _ at_join with "[node Hrecords Hleft Hsibling Hcount Hcapacity Hdirection Hslots]"). (* iApply with wp_wand connects the established WP to the postcondition expected by the surrounding code *)
    + wp_auto.
      case_bool_decide as Hodd. (* case_bool_decide splits the Boolean test and introduces its corresponding fact in each branch *)
      * wp_auto. case_bool_decide as Hmax.
        -- wp_pures. subst at_join. iSplit; first done. iFrame "node".
           iExists header. iSplit; first by iPureIntro; left.
           rewrite /owns_write_image /owns_node_fields /= Hsibling. iFrame.
        -- wp_pures.
           iAssert (owns_write_image addr (write_image header records)) with "[-node]" as "Himage". (* iAssert packages ownership of the individual header and record fields into the image resource *)
           { rewrite /owns_write_image /owns_node_fields /= Hsibling. iFrame. }
           wp_bind (insert_store_with_locals InsertDirection node_ptr null key_ptr ptr_ptr). (* wp_bind isolates the direction counter update so the surrounding code can be handled afterward *)
           iApply (wp_FASTInsert_add_direction node_ptr null key_ptr ptr_ptr addr (W64 0) key ptr (* iApply uses wp_FASTInsert_add_direction for the generated direction increment, preserving the decoded contents *)
             old header records (proj1 Hclean) with "[$Hatomic node Himage]").
           { rewrite /insert_store_locals /=. by iFrame. }
           iNext. iIntros "([Hnode _] & Himage & %Hsafe)".
           wp_pures. subst at_join. iSplit; first done. iFrame "Hnode".
           iExists (add_direction header (W64 1)). iSplit; first by iPureIntro; right.
           iFrame.
      * wp_pures. subst at_join. iSplit; first done. iFrame "node".
        iExists header. iSplit; first by iPureIntro; left.
        rewrite /owns_write_image /owns_node_fields /= Hsibling. iFrame.
    + iIntros (result) "(-> & Hnode & %updated & %Hupdated & Himage)".
      wp_pures.
      assert (Hroom_nat : (length old.(node_valid_pairs) < old.(node_capacity))%nat) by lia.
      destruct (clean_entry_layout old header records Hclean)
        as (entries & sentinel & unused & -> & Hentries & Hnil & Hnonnull & Hunique).
      destruct (prepare_insert_has_spare old header entries sentinel unused (proj1 Hclean) Hentries Hroom_nat)
        as (spare & unused' & ->).
      assert (Hsafe : recoverable_node_image old updated (entries ++ sentinel :: spare :: unused')).
      { destruct Hupdated as [-> | ->]; [exact (proj1 Hclean) | by apply recoverable_node_image_add_direction, Hclean]. } (* apply uses recoverable_node_image_add_direction for recoverability after changing just the direction field *)
      assert (Hsame : updated.(Image.Node.Cnt') = header.(Image.Node.Cnt') ∧
        updated.(Image.Node.Records') = header.(Image.Node.Records') ∧
        updated.(Image.Node.LeftmostPtr') = header.(Image.Node.LeftmostPtr')).
      { destruct Hupdated as [-> | ->]; done. }
      destruct Hsame as (Hcnt_eq & Hrec_eq & Hleft_eq).
      assert (Hnext_count : sint.Z (word.add updated.(Image.Node.Cnt') (W64 1)) = Z.of_nat (S (length entries))).
      { rewrite Hcnt_eq. rewrite Hentries. word. }
      assert (Hbounds : insert_store_bounds InsertSentinel
        (write_image updated (entries ++ sentinel :: spare :: unused')) (length entries) (W64 0)).
      { cbn [insert_store_bounds write_image image_node]. rewrite Hrec_eq.
        split; [rewrite Hcnt_eq Hcount Hentries; reflexivity | split; first exact Hnext_count].
        rewrite Hslice length_app /=. lia. }
      assert (Hunique' : NoDup (updated.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' entries))
        by now rewrite Hleft_eq.
      wp_bind (insert_store_with_locals InsertSentinel node_ptr null key_ptr ptr_ptr). (* wp_bind isolates the store preparing the next sentinel so the surrounding code can be handled afterward *)
      iApply (wp_FASTInsert_prepare_sentinel node_ptr null key_ptr ptr_ptr addr (W64 0) key ptr (* iApply uses wp_FASTInsert_prepare_sentinel for the generated store preparing the next nil sentinel *)
        old updated entries sentinel spare unused' Hnil Hnonnull Hunique' Hsafe Hbounds with
        "[$Hatomic Hnode Himage]").
      { rewrite /insert_store_locals /=. by iFrame. }
      iNext. iIntros "([Hnode _] & Himage & %Hprepared)".
      wp_pures.
      wp_apply (wp_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_insert_fence for the modeled fence step with no change to the owned image *)
      iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
      iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
      wp_auto.
      wp_apply (wp_insert_cacheline_boundary with "[//]") as (boundary) "_" --no-auto. (* wp_apply uses wp_insert_cacheline_boundary for the cache-line boundary test on the record index *)
      wp_bind (if: #boundary then _ else _)%E. (* wp_bind isolates the conditional cache-line flush so the surrounding code can be handled afterward *)
      set (after_flush := (λ result : val,
        ⌜result = execute_val⌝ ∗ node_ptr ↦ addr ∗
        addr.[AtomicFast.Node.t, "Cnt"] ↦ updated.(Image.Node.Cnt') ∗
        addr.[AtomicFast.Node.t, "Records"] ↦ updated.(Image.Node.Records'))%I).
      iApply (wp_wand _ _ _ after_flush with "[Hnode Hcount Hrecords]"). (* iApply with wp_wand keeps the prepared node image available across the optional flush *)
      * destruct boundary.
        -- wp_auto.
           assert (Hlast : (Z.of_nat (S (length entries)) < sint.Z updated.(Image.Node.Records').(slice.len))%Z)
             by exact (proj2 (proj2 Hbounds)).
           rewrite Hnext_count decide_True; last lia.
           wp_pures.
           wp_apply (wp_insert_flush with "[//]") --no-auto. (* wp_apply uses wp_insert_flush for the modeled flush call on the selected record *)
           wp_pures. subst after_flush. by iFrame.
        -- wp_pures. subst after_flush. by iFrame.
      * iIntros (result) "(-> & Hnode & Hcount & Hrecords)".
        set (next := Image.Record.mk spare.(Image.Record.Key') null).
        assert (Hready : insert_ready old updated entries sentinel next unused').
        {
          unfold insert_ready.
          assert (Hbeforecount : sint.Z updated.(Image.Node.Cnt') = Z.of_nat (length entries))
            by exact (proj1 Hbounds).
          assert (Hnewslice : sint.Z updated.(Image.Node.Records').(slice.len) =
            Z.of_nat (length (entries ++ sentinel :: next :: unused')))
            by (rewrite Hrec_eq Hslice !length_app; reflexivity).
          assert (Hnewmarker : updated.(Image.Node.LeftmostPtr') ≠ null) by now rewrite Hleft_eq.
          repeat first [assumption | reflexivity | split]. lia.
        }
        iSpecialize ("Hloop" $! node_ptr key_ptr ptr_ptr old updated entries sentinel next unused'
          with "[] Hlocked [$Hnode $key $ptr] [Hrecords Hleft Hsibling Hcount Hcapacity Hdirection Hslots]").
        { iPureIntro. by split. }
        { rewrite /owns_write_image /owns_node_fields /=. iFrame. }
        do 3 wp_pure.
        iExact "Hloop".
  - wp_pure. wp_auto.
    wp_apply (wp_Mutex__Unlock with "[$Hsync $Hmutex $Hlocked Hrecords Hleft Hsibling Hcount Hcapacity Hdirection Hslots]") --no-auto. (* wp_apply uses wp_Mutex__Unlock for mutex release, returning the protected resources to the mutex *)
    {
      iExists old, (write_image header records). iSplit.
      - iPureIntro. exact (conj Haddr (conj Hclean (conj Hmarker Hslice))).
      - rewrite /owns_write_image /owns_node_fields /= Hsibling. iFrame.
    }
    wp_auto. iApply ("Hfull" $! old (write_image header records)).
    iPureIntro. split; [exact (conj Haddr (conj Hclean (conj Hmarker Hslice))) | lia].
Qed.

End InsertEntry.

(** [prefix] still occupies its original slots. [shifted] is already one
    slot to the right. In between is the original sentinel or the first
    shifted record, whose equal pointer masks the copy immediately to its right *)
Definition insert_loop_records prefix shifted sentinel next unused : list Image.Record.t := (* describe the loop layout as the untouched prefix, the slot being prepared, the shifted records, and the remaining slots *)
  prefix ++ hd sentinel shifted :: shifted ++ next :: unused.

Definition insert_loop_head old header original prefix shifted sentinel next unused (* relate the loop index and shifted records to the original layout and its recoverable contents *)
    (key i : w64) : Prop :=
  original = prefix ++ shifted /\
  Forall (fun record => (uint.Z key < uint.Z record.(Image.Record.Key'))%Z) shifted /\
  sint.Z i = (Z.of_nat (length prefix) - 1)%Z /\
  recoverable_node_image old header (insert_loop_records prefix shifted sentinel next unused).

Local Lemma insert_loop_ready_bounds old header original prefix shifted sentinel next unused key i : (* {the prepared layout and the loop-head invariant} loop bounds {the index and its successor describe the prefix boundary and the destination is within the slice} *)
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original prefix shifted sentinel next unused key i ->
  (sint.Z i < Z.of_nat (length original))%Z /\
  sint.Z (word.add i (W64 1)) = Z.of_nat (length prefix) /\
  (Z.of_nat (length prefix) < sint.Z header.(Image.Node.Records').(slice.len))%Z.
Proof.
  intros (Hrecover & Hroom & Hentries & _ & _ & _ & _ & _ & _ & Hslice)
    (Hsplit & _ & Hindex & _).
  pose proof Hrecover as (Hw & _).
  pose proof Hw as (_ & Hcapacity & _).
  assert (Hprefix : (length prefix <= length original)%nat). (* assert derives a bound on the untouched prefix from the split of the original records *)
  { rewrite Hsplit length_app. lia. }
  rewrite length_app /= in Hslice.
  split; first lia. split; last lia.
  rewrite word.signed_add Hindex.
  change (sint.Z (W64 1)) with 1%Z.
  rewrite word.swrap_inrange; [lia | cbn; lia].
Qed.

Local Lemma insert_loop_ready_at_start old header original sentinel next unused key : (* {an insert-ready node image} initial loop head {the loop invariant holds with no shifted records and the index at count minus one} *)
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original original [] sentinel next unused key
    (word.sub header.(Image.Node.Cnt') (W64 1)).
Proof.
  intros (Hrecover & Hroom & Hentries & Hcount & _).
  pose proof Hrecover as (Hw & _).
  pose proof Hw as (_ & Hcapacity & _).
  unfold insert_loop_head.
  split; first by rewrite app_nil_r.
  split; first constructor. (* split uses a constructor for the empty shifted suffix before proving the index and image conditions *)
  split; [word | exact Hrecover].
Qed.

Local Lemma insert_loop_last_pointer left prefix (source : Image.Record.t) : (* {a prefix ending in the source record} last_pointer {returns the source record's pointer} *)
  last_pointer left (prefix ++ [source]) = source.(Image.Record.Ptr').
Proof. unfold last_pointer. by rewrite fold_left_app. Qed. (* rewrite with fold_left_app reduces the final pointer lookup to the single appended source record *)

Local Lemma insert_loop_active_pointer old header original prefix source shifted sentinel next unused : (* {the prepared layout split into a prefix, source record, and shifted suffix} active source pointers {the source is non-nil and differs from the first shifted pointer when it exists} *)
  insert_ready old header original sentinel next unused ->
  original = (prefix ++ [source]) ++ shifted ->
  source.(Image.Record.Ptr') ≠ null /\
  (forall first rest, shifted = first :: rest ->
    first.(Image.Record.Ptr') ≠ null /\ source.(Image.Record.Ptr') ≠ first.(Image.Record.Ptr')).
Proof.
  intros (_ & _ & _ & _ & _ & _ & Hnonnull & Hunique & _) ->.
  rewrite -app_assoc !map_app /= in Hnonnull.
  rewrite -app_assoc map_app /= in Hunique.
  split.
  - intro Hnil. apply Hnonnull. apply in_or_app. right. by left.
  - intros first rest ->. simpl in Hnonnull, Hunique.
    split.
    + intro Hnil. apply Hnonnull. apply in_or_app. right. by right; left.
    + intro Hequal.
      change (NoDup ((header.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' prefix) ++
        source.(Image.Record.Ptr') :: first.(Image.Record.Ptr') :: map Image.Record.Ptr' rest)) in Hunique.
      apply stdpp.list_relations.list.NoDup_app in Hunique as (_ & _ & Htail). (* apply uses stdpp.list_relations.list.NoDup_app for the distinctness conditions for each part and across the concatenation *)
      apply stdpp.list_relations.list.NoDup_cons in Htail as [Hfresh _]. (* apply uses stdpp.list_relations.list.NoDup_cons for the fact that the head is absent from the tail, whose elements are distinct *)
      apply Hfresh. rewrite Hequal. by left.
Qed.

Local Lemma insert_loop_masked_image old header original prefix source shifted sentinel next unused key i : (* {the prepared original layout and an active source at the loop head} copy the active pointer {the destination can be masked while preserving the recoverable old state} *)
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ->
  recoverable_node_image old header
    ((prefix ++ [source]) ++ Image.Record.mk (hd sentinel shifted).(Image.Record.Key')
       source.(Image.Record.Ptr') :: shifted ++ next :: unused).
Proof.
  intros Hready (Hsplit & _ & _ & Hrecover).
  destruct (insert_loop_active_pointer _ _ _ _ _ _ _ _ _ Hready Hsplit) as [Hsource Hnext]. (* destruct uses insert_loop_active_pointer, which shows that the active source pointer is non-nil and distinct from the next shifted pointer, if one exists *)
  destruct Hready as (_ & _ & _ & _ & Hsentinel & Hnil & Hnonnull & Hunique & _).
  unfold insert_loop_records in Hrecover.
  rewrite Hsplit in Hnonnull, Hunique.
  destruct shifted as [|[copied_key copied_ptr] shifted].
  - simpl in Hrecover |- *.
    rewrite app_nil_r in Hnonnull, Hunique.
    rewrite <- (insert_loop_last_pointer header.(Image.Node.LeftmostPtr') prefix source) at 1.
    apply recoverable_node_image_mask_old_sentinel; try assumption. (* apply uses recoverable_node_image_mask_old_sentinel, which shows that copying the preceding pointer into the old sentinel masks that slot and leaves the next sentinel in place *)
    by rewrite insert_loop_last_pointer.
  - destruct (Hnext _ _ eq_refl) as [Hcopied Hdistinct]. simpl in Hcopied, Hdistinct.
    simpl in Hrecover |- *.
    rewrite <- (insert_loop_last_pointer header.(Image.Node.LeftmostPtr') prefix source) at 1.
    eapply recoverable_node_image_move_mask; try assumption; (* eapply uses recoverable_node_image_move_mask, which shows that copying the predecessor pointer over the moved record masks one copy and leaves the old contents recoverable *)
      by rewrite insert_loop_last_pointer.
Qed.

Section InsertShift. (* prove one right-to-left shift of a record in the generated loop *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ShiftSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ShiftSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition insert_shift_code : expr := (* extract the branch of the loop that shifts a record to the right *)
  ltac:(let code := eval unfold insert_remainder in insert_remainder in
    lazymatch code with
    | context[App (App (App (Val (@do_for _ _)) _) (Rec BAnon BAnon (If _ ?shift _))) _] =>
        exact shift
    end).

Definition FASTInsert_shift_body (node_param i_param : loc) : expr := (* substitute the node and index parameter locations into the shift branch *)
  subst "node" (#node_param)%V (subst "i" (#i_param)%V insert_shift_code).

(** this is the generated [Records[i].Key > key] branch. The index
    resource still holds [i] on exit. The loop's post statement will
    decrement it to the value stated in the next-head facts *)
Lemma wp_FASTInsert_shift_iteration node_param i_param addr old header original (* {owned loop-head layout whose source key is greater than the inserted key} generated shift iteration {moves the source right and returns an owned recoverable layout for the next loop index} *)
    prefix source shifted sentinel next unused (key i : w64) :
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ->
  (uint.Z key < uint.Z source.(Image.Record.Key'))%Z ->
  let before := write_image header (insert_loop_records (prefix ++ [source]) shifted sentinel next unused) in
  let after := write_image header (insert_loop_records prefix (source :: shifted) sentinel next unused) in
  {{{ is_pkg_init atomic ∗ node_param ↦ addr ∗ i_param ↦ i ∗ owns_write_image addr before }}}
    FASTInsert_shift_body node_param i_param
  {{{ RET execute_val; node_param ↦ addr ∗ i_param ↦ i ∗ owns_write_image addr after ∗
      ⌜insert_loop_head old header original prefix (source :: shifted) sentinel next unused key
        (word.sub i (W64 1))⌝ }}}.
Proof.
  intros Hready Hhead Hgreater before after.
  destruct Hhead as (Hsplit & Hgreater_suffix & Hindex & Hbefore).
  assert (Hhead : insert_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i)
    by exact (conj Hsplit (conj Hgreater_suffix (conj Hindex Hbefore))).
  destruct (insert_loop_ready_bounds _ _ _ _ _ _ _ _ _ _ Hready Hhead) as (Hub & Hnext & Hlen). (* destruct uses insert_loop_ready_bounds to derive the loop index and destination bounds from the prepared layout and loop invariant *)
  assert (Hi : sint.Z i = Z.of_nat (length prefix)).
  { rewrite length_app /= in Hindex. lia. }
  assert (Hplus : length (prefix ++ [source]) = S (length prefix)).
  { rewrite length_app /=. lia. }
  assert (Hsource : source.(Image.Record.Ptr') ≠ null).
  { exact (proj1 (insert_loop_active_pointer _ _ _ _ _ _ _ _ _ Hready Hsplit)). }
  assert (Hlookup : before.(image_records) !! length prefix = Some source).
  { subst before. cbn [write_image image_records]. unfold insert_loop_records.
    rewrite <- app_assoc. apply list_lookup_middle. reflexivity. } (* apply uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
  set (mid := masked_key_image header (prefix ++ [source]) (shifted ++ next :: unused)
    source.(Image.Record.Ptr') (hd sentinel shifted).(Image.Record.Key')).
  assert (Hmiddle : insert_image_old_or_new old old mid).
  { left. exact (insert_loop_masked_image _ _ _ _ _ _ _ _ _ _ _ Hready Hhead). }
  assert (Hmasked_write : apply_node_write before
    (WriteRecordPointer (length (prefix ++ [source])) source.(Image.Record.Ptr')) = Some mid).
  { subst before mid. unfold insert_loop_records, masked_key_image.
    destruct (hd sentinel shifted); apply apply_node_write_pointer_at_split. } (* apply uses apply_node_write_pointer_at_split for the pointer update at the slot after the unchanged prefix *)
  assert (Hbounds : insert_store_bounds InsertLoopCopyPointer before (length prefix) i).
  { cbn [insert_store_bounds before write_image image_node]. rewrite <- Hplus. auto. }
  assert (Hpointer_event : insert_store_event InsertLoopCopyPointer before (length prefix) key null =
    Some (WriteRecordPointer (length (prefix ++ [source])) source.(Image.Record.Ptr'))).
  { cbn [insert_store_event]. by rewrite Hlookup Hplus. }
  iIntros (Φ) "(#Hatomic & Hnode & Hindex & Himage) HΦ".
  rewrite /FASTInsert_shift_body /insert_shift_code /=.
  wp_bind (insert_store_with_locals InsertLoopCopyPointer node_param i_param null null). (* wp_bind isolates the loop store copying a pointer to the destination slot so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_store_old_or_new InsertLoopCopyPointer node_param i_param null null addr (* iApply uses wp_FASTInsert_store_old_or_new to lift an old-or-new image guarantee from a modeled write to the corresponding generated store *)
    (length prefix) i key null old old before _ mid Hbounds Hpointer_event Hmasked_write
    (or_introl Hbefore) Hmiddle with "[$Hatomic $Himage Hnode Hindex]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hindex) & Himage & %Hsafe_images)".
  wp_pures.
  wp_apply (wp_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_insert_fence for the modeled fence step with no change to the owned image *)
  wp_pures.
  assert (Hkey_lookup : mid.(image_records) !! length prefix = Some source).
  { subst mid. cbn [masked_key_image write_image image_records].
    rewrite <- app_assoc. apply list_lookup_middle. reflexivity. } (* rewrite identifies the record at the index immediately after the prefix *)
  assert (Hkey_event : insert_store_event InsertLoopCopyKey mid (length prefix) key null =
    Some (WriteRecordKey (length (prefix ++ [source])) source.(Image.Record.Key'))).
  { cbn [insert_store_event]. by rewrite Hkey_lookup Hplus. }
  assert (Hkey_bounds : insert_store_bounds InsertLoopCopyKey mid (length prefix) i) by exact Hbounds.
  wp_bind (insert_store_with_locals InsertLoopCopyKey node_param i_param null null). (* wp_bind isolates the loop store copying the shifted key so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_write_masked_key node_param i_param null null addr i key null (* iApply uses wp_FASTInsert_write_masked_key for the generated key store that preserves the masked layout *)
    InsertLoopCopyKey (length prefix) old old header (prefix ++ [source]) (shifted ++ next :: unused)
    source.(Image.Record.Ptr') (hd sentinel shifted).(Image.Record.Key') source.(Image.Record.Key')
    Hsource (insert_loop_last_pointer _ _ _) Hmiddle Hkey_bounds Hkey_event
    with "[$Hatomic $Himage Hnode Hindex]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hindex) & Himage & %Hkey_images)".
  assert (Hafter_eq : after = masked_key_image header (prefix ++ [source]) (shifted ++ next :: unused)
      source.(Image.Record.Ptr') source.(Image.Record.Key')).
  { subst after. unfold insert_loop_records, masked_key_image.
    rewrite <- app_assoc. by destruct source. }
  assert (Hafter_rec : recoverable_node_image old header after.(image_records)).
  { pose proof (Hkey_images after (or_intror Hafter_eq)) as Hsafe.
    destruct Hsafe as [Hsafe | Hsafe]; exact Hsafe. }
  assert (Hnext_head :
    insert_loop_head old header original prefix (source :: shifted) sentinel next unused key
      (word.sub i (W64 1))).
  {
    unfold insert_loop_head.
    split; first by rewrite Hsplit -app_assoc.
    split; first by constructor.
    split; last exact Hafter_rec.
    pose proof Hbefore as (Hwf & _).
    pose proof Hwf as (_ & Hcapacity & Hused & _).
    pose proof Hready as (_ & _ & Hentry_count & _).
    word.
  }
  iEval (rewrite -Hafter_eq) in "Himage".
  wp_pures.
  wp_apply (wp_insert_fence with "[//]") --no-auto.
  iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  wp_auto.
  wp_apply (wp_insert_cacheline_boundary with "[//]") as (boundary) "_" --no-auto. (* wp_apply uses wp_insert_cacheline_boundary for the cache-line boundary test on the record index *)
  destruct boundary.
  - wp_auto.
    rewrite Hnext decide_True; last lia.
    wp_pures.
    wp_apply (wp_insert_flush with "[//]") --no-auto. (* wp_apply uses wp_insert_flush for the modeled flush call on the selected record *)
    wp_pures.
    iApply "HΦ". rewrite /owns_write_image. iFrame. done.
  - wp_pures.
    iApply "HΦ". rewrite /owns_write_image. iFrame. done.
Qed.

End InsertShift.

Section InsertFor. (* prove the generated loop by iterating the record-shift guarantee *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection ForSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "ForSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition insert_for_code : expr := (* extract the generated loop, including its guard and index update *)
  ltac:(let code := eval unfold insert_remainder in insert_remainder in
    lazymatch code with
    | context[App (App (App (Val (@do_for _ _)) ?cond) ?body) ?post] =>
        exact (App (App (App (Val do_for) cond) body) post)
    end).

Local Definition insert_found_code : expr := (* extract the loop branch that runs when the insertion position is found *)
  ltac:(let code := eval unfold insert_for_code in insert_for_code in
    lazymatch code with
    | App (App (App _ _) (Rec BAnon BAnon (If _ _ ?found))) _ => exact found
    end).

Local Definition subst_insert_loop (node_param key_param ptr_param inserted_param i_param : loc) (code : expr) : expr := (* replace the generated loop's local names with their concrete parameter locations *)
  subst "node" (#node_param)%V (subst "key" (#key_param)%V (subst "ptr" (#ptr_param)%V
    (subst "inserted" (#inserted_param)%V (subst "i" (#i_param)%V code)))).

Definition FASTInsert_for node_param key_param ptr_param inserted_param i_param : expr := (* instantiate the generated loop with its local variable locations *)
  subst_insert_loop node_param key_param ptr_param inserted_param i_param insert_for_code.

Definition FASTInsert_found_body node_param key_param ptr_param inserted_param i_param : expr := (* instantiate the branch that publishes the insertion inside the loop *)
  subst_insert_loop node_param key_param ptr_param inserted_param i_param insert_found_code.

Definition insert_for_locals node_param key_param ptr_param inserted_param i_param (* describe ownership of the input variables, the current index, and a false inserted flag *)
    (addr : loc) (key : w64) (ptr : loc) (i : w64) : iProp Σ :=
  (node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗ inserted_param ↦ false ∗ i_param ↦ i)%I.

(** a proof of the branch that finds the insertion position can be
    supplied independently. If every iteration takes the shift branch,
    the loop exits with an empty unshifted prefix and [inserted = false] *)
Lemma wp_FASTInsert_shift_loop node_param key_param ptr_param inserted_param i_param addr (* {a prepared loop image, owned locals, and a contract for the found-position branch} generated shift loop {returns with the front-insert layout or the found branch's postcondition} *)
    old header original sentinel next unused (key : w64) (ptr : loc)
    start_prefix start_shifted (start_i : w64) (Q : iProp Σ) :
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original start_prefix start_shifted sentinel next unused key start_i ->
  is_pkg_init atomic ∗
  insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr start_i ∗
  owns_write_image addr (write_image header (insert_loop_records start_prefix start_shifted sentinel next unused)) -∗
  □ (∀ i prefix source shifted,
    ⌜insert_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ∧
       (uint.Z source.(Image.Record.Key') <= uint.Z key)%Z⌝ -∗
    insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i -∗
    owns_write_image addr (write_image header (insert_loop_records (prefix ++ [source]) shifted sentinel next unused)) -∗
    WP FASTInsert_found_body node_param key_param ptr_param inserted_param i_param
      {{ result, ⌜result = break_val⌝ ∗ Q }}) -∗
  WP FASTInsert_for node_param key_param ptr_param inserted_param i_param
    {{ result, ⌜result = execute_val⌝ ∗
      ((∃ i, ⌜insert_loop_head old header original [] original sentinel next unused key i⌝ ∗
             insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i ∗
             owns_write_image addr (write_image header (insert_loop_records [] original sentinel next unused))) ∨ Q) }}.
Proof.
  intros Hready Hstart.
  iIntros "(#Hatomic & (Hnode & Hkey & Hptr & Hinserted & Hindex) & Himage) #Hfound".
  iAssert (∃ (i : w64) prefix shifted, (* iAssert packages the shifting layout, index, locals, and owned image as the loop invariant *)
      "%Hhead" ∷ ⌜insert_loop_head old header original prefix shifted sentinel next unused key i⌝ ∗
      "Hnode" ∷ node_param ↦ addr ∗ "Hkey" ∷ key_param ↦ key ∗ "Hptr" ∷ ptr_param ↦ ptr ∗
      "Hinserted" ∷ inserted_param ↦ false ∗ "Hindex" ∷ i_param ↦ i ∗
      "Himage" ∷ owns_write_image addr (write_image header (insert_loop_records prefix shifted sentinel next unused)))%I
    with "[Hnode Hkey Hptr Hinserted Hindex Himage]" as "HI".
  { iExists start_i, start_prefix, start_shifted. rewrite /named. iFrame. done. }
  rewrite /FASTInsert_for /subst_insert_loop /insert_for_code /=.
  wp_pures.
  wp_for "HI". (* wp_for uses the loop rule, establishing the body from the supplied loop invariant *)
  rename prefix0 into unshifted.
  assert (Hzero : sint.Z (W64 0) = 0%Z) by reflexivity.
  rewrite Hzero.
  wp_if_destruct. (* wp_if_destruct verifies the two generated conditional branches under their respective tests *)
  - destruct unshifted as [|source prefix] using rev_ind.
    { destruct Hhead as (_ & _ & Hindex & _). simpl in Hindex. exfalso. lia. }
    destruct (insert_loop_ready_bounds _ _ _ _ _ _ _ _ _ _ Hready Hhead) as (_ & Hnext & Hlen).
    assert (Hi : sint.Z i = Z.of_nat (length prefix)).
    { destruct Hhead as (_ & _ & Hindex & _). rewrite length_app /= in Hindex. lia. }
    assert (Hlookup : insert_loop_records (prefix ++ [source]) shifted sentinel next unused !!
      length prefix = Some source).
    { unfold insert_loop_records. rewrite <- app_assoc. by apply list_lookup_middle. } (* apply uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
    iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
    iEval (unfold owns_records) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([HsourceKey HsourcePtr] & Hput)". (* iDestruct uses big_sepL_lookup_acc for access to one record in the separating conjunction, with a way to rebuild it *)
    wp_auto.
    rewrite Hi decide_True; last (rewrite length_app /= in Hlen; lia).
    wp_auto.
    iDestruct ("Hput" with "[$HsourceKey $HsourcePtr]") as "Hslots".
    iAssert (owns_write_image addr (write_image header (insert_loop_records (prefix ++ [source]) shifted sentinel next unused))) (* iAssert packages ownership of the individual header and record fields into the image resource *)
      with "[Hrecords Hfields Hslots]" as "Himage".
    { rewrite /owns_write_image /=. by iFrame. }
    case_bool_decide as Hgreater. (* case_bool_decide splits the Boolean test and introduces its corresponding fact in each branch *)
    + wp_pures.
      iApply (wp_FASTInsert_shift_iteration with "[$Hatomic $Hnode $Hindex $Himage]"); [exact Hready | exact Hhead | exact Hgreater |]. (* iApply uses wp_FASTInsert_shift_iteration to move one record right and reestablish the recoverable loop layout *)
      iNext. iIntros "(Hnode & Hindex & Himage & %Hnext_head)".
      wp_for_post. (* wp_for_post uses the loop-post rule, returning to the next iteration with the reestablished invariant *)
      iExists (word.sub i (W64 1)), prefix, (source :: shifted).
      rewrite /named. iFrame. done.
    + wp_pures.
      iPoseProof ("Hfound" $! i prefix source shifted with "[] [Hnode Hkey Hptr Hinserted Hindex] Himage") as "Hbranch".
      { iPureIntro. split; first exact Hhead. lia. }
      { rewrite /insert_for_locals. by iFrame. }
      iApply (wp_wand with "Hbranch"). (* iApply with wp_wand connects publication in the selected branch to the loop exit rule *)
      iIntros (result) "(-> & HQ)".
      iApply wp_for_post_break. iSplit; first done. by iRight. (* iApply uses wp_for_post_break for the loop-exit rule, transferring the break result to the continuation *)
  - assert (Hempty : unshifted = []).
    { destruct Hhead as (_ & _ & Hindex & _). destruct unshifted; [reflexivity | simpl in Hindex; exfalso; lia]. }
    subst unshifted.
    assert (Horiginal : original = shifted) by exact (proj1 Hhead).
    subst shifted.
    iSplit; first done. iLeft. iExists i. rewrite /insert_for_locals. iFrame. done.
Qed.

End InsertFor.

Section InsertLoopEntry. (* connect the prepared insert layout to the generated loop and its following code *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection LoopEntrySemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "LoopEntrySemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition insert_after_for_code : expr := (* extract the generated code that runs after the loop *)
  ltac:(let code := eval unfold insert_remainder in insert_remainder in
    lazymatch code with
    | context[App (App (Val (@exception_seq _ _)) (Rec BAnon BAnon ?rest))
        (App (Rec BAnon (BNamed "i") _) _)] => exact rest
    end).

Definition FASTInsert_after_for (node_param key_param ptr_param inserted_param : loc) : expr := (* instantiate the post-loop code with the node and insertion parameter locations *)
  (exception_do (subst_insert_loop node_param key_param ptr_param inserted_param null insert_after_for_code))%E.

(** the generated loop starts from the ready image supplied by [wp_FASTInsert_entry]. The two remaining continuations are the insertion branch in the
    loop and the code after the loop *)
Lemma wp_FASTInsert_loop_entry_shifts node_param key_param ptr_param addr (* {the prepared image and continuations for the found branch and after-loop code} generated loop entry and shifts {starts at count minus one and delivers the selected loop result to the following code} *)
    old header original sentinel next unused (key : w64) (ptr : loc)
    (Q : loc -> loc -> iProp Σ) (Φ : val -> iProp Σ) :
  insert_ready old header original sentinel next unused ->
  is_pkg_init atomic ∗ node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗
  owns_write_image addr (write_image header (original ++ sentinel :: next :: unused)) -∗
  (∀ inserted_param i_param, □ (∀ i prefix source shifted,
    ⌜insert_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ∧
       (uint.Z source.(Image.Record.Key') <= uint.Z key)%Z⌝ -∗
    insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i -∗
    owns_write_image addr (write_image header (insert_loop_records (prefix ++ [source]) shifted sentinel next unused)) -∗
    WP FASTInsert_found_body node_param key_param ptr_param inserted_param i_param
      {{ result, ⌜result = break_val⌝ ∗ Q inserted_param i_param }})) -∗
  (∀ inserted_param i_param,
    ((∃ i, ⌜insert_loop_head old header original [] original sentinel next unused key i⌝ ∗
       insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i ∗
       owns_write_image addr (write_image header (insert_loop_records [] original sentinel next unused))) ∨
      Q inserted_param i_param) -∗
    WP FASTInsert_after_for node_param key_param ptr_param inserted_param {{ Φ }}) -∗
  WP FASTInsert_loop_entry node_param key_param ptr_param {{ Φ }}.
Proof.
  intros Hready.
  pose proof (insert_loop_ready_at_start _ _ _ _ _ _ key Hready) as Hstart. (* pose proof uses insert_loop_ready_at_start, which shows that the loop invariant holds when scanning starts at the last original record *)
  iIntros "(#Hatomic & Hnode & Hkey & Hptr & Himage) #Hfound Hfinish".
  rewrite /FASTInsert_loop_entry /insert_remainder /=.
  iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
  wp_pures. wp_alloc inserted_param as "Hinserted".
  wp_pures. wp_store.
  wp_pures. wp_alloc i_param as "Hindex".
  wp_pures. wp_load. wp_pures. wp_load. wp_pures. wp_store.
  iAssert (owns_write_image addr (write_image header (insert_loop_records original [] sentinel next unused))) (* iAssert packages ownership of the individual header and record fields into the image resource *)
    with "[Hrecords Hleft Hsibling Hcount Hcapacity Hdirection Hslots]" as "Himage".
  { rewrite /owns_write_image /owns_node_fields /insert_loop_records /=. by iFrame. }
  do 4 wp_pure.
  wp_bind (FASTInsert_for node_param key_param ptr_param inserted_param i_param). (* wp_bind isolates the generated insertion loop so the surrounding code can be handled afterward *)
  iApply (wp_wand with "[Hnode Hkey Hptr Hinserted Hindex Himage]"). (* iApply with wp_wand connects the established WP to the postcondition expected by the surrounding code *)
  {
    iApply (wp_FASTInsert_shift_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (* iApply uses wp_FASTInsert_shift_loop to run the shift loop until it finds an insertion position or reaches the front *)
      (Q inserted_param i_param) Hready Hstart with "[$Hatomic $Himage Hnode Hkey Hptr Hinserted Hindex]").
    { rewrite /insert_for_locals. by iFrame. }
    iApply "Hfound".
  }
  iIntros (result) "(-> & Hexit)".
  iSpecialize ("Hfinish" $! inserted_param i_param with "Hexit").
  do 3 wp_pure.
  iExact "Hfinish".
Qed.

End InsertLoopEntry.

From stdpp Require Import sorting. (* use sorted-list definitions and lemmas for the key order proofs *)

Local Lemma insert_ready_pairs old header original sentinel next unused : (* {an insert-ready original layout} decode the original entries {the abstract valid pairs are precisely the original records' pairs} *)
  insert_ready old header original sentinel next unused ->
  old.(node_valid_pairs) = map record_pair original.
Proof.
  intros (Hrecover & _ & _ & _ & Hsentinel & _ & Hnonnull & Hunique & _).
  destruct Hrecover as (_ & _ & _ & _ & Hdecode & _). (* destruct extracts the decoding equality from the recoverable image *)
  rewrite <- Hdecode. (* rewrite and exact identify the abstract pairs with the unmasked original records before the sentinel *)
  exact (valid_pairs_unmasked_prefix _ _ _ _ Hunique Hnonnull Hsentinel).
Qed.

Local Lemma sorted_prefix_below_key (prefix suffix : list Z) last_key key : (* {a strictly ordered list with a prefix ending at a key at most the supplied key} prefix ordering {every key through that last prefix key is at most the supplied key} *)
  StronglySorted Z.lt (prefix ++ last_key :: suffix) ->
  (last_key <= key)%Z ->
  Forall (fun preceding => (preceding <= key)%Z) (prefix ++ [last_key]).
Proof.
  intros Hsorted Hlast.
  induction prefix as [|first prefix IH]. (* induction handles the base case and reduces the inductive case to a shorter part of the prefix *)
  - constructor; [exact Hlast | constructor].
  - apply StronglySorted_inv in Hsorted as [Hsorted Hgreater]. (* apply uses StronglySorted_inv for the tail ordering and the relation between the head and all later elements *)
    rewrite List.Forall_forall in Hgreater.
    assert (Hin : In last_key (prefix ++ last_key :: suffix)) by (apply in_or_app; right; by left).
    specialize (Hgreater _ Hin).
    constructor; [lia | by apply IH].
Qed.

Local Lemma insert_spec_at_partition prefix suffix key ptr : (* {a prefix with keys at most the new key and a suffix with keys above it} insert_spec {places the new pair between the prefix and suffix} *)
  Forall (fun pair => (uint.Z (fst pair) <= uint.Z key)%Z) prefix ->
  Forall (fun pair => (uint.Z key < uint.Z (fst pair))%Z) suffix ->
  insert_spec (prefix ++ suffix) key ptr = prefix ++ (key, ptr) :: suffix.
Proof.
  intros Hprefix Hsuffix. induction Hprefix as [|first prefix Hfirst Hprefix IH]. (* induction handles the base case and reduces the inductive case to a shorter part of the ordered prefix and its elementwise condition *)
  - destruct suffix as [|first suffix]; first reflexivity. (* destruct splits suffix into its possible constructors *)
    inversion Hsuffix as [|? ? Hfirst _]; subst.
    cbn [app insert_spec]. by rewrite (proj2 (Z.ltb_lt _ _) Hfirst).
  - cbn [app insert_spec]. rewrite (proj2 (Z.ltb_ge _ _) Hfirst). by f_equal.
Qed.

Local Lemma insert_loop_publish_pairs addr key ptr old new header original prefix source shifted sentinel next unused i : (* {a legal successful insert and a loop position with a source key at most the new key} insert at the loop position {the decoded pairs of the proposed layout equal the abstract insert result} *)
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ->
  (uint.Z source.(Image.Record.Key') <= uint.Z key)%Z ->
  insert_step addr key ptr old true new ->
  new.(node_valid_pairs) = map record_pair ((prefix ++ [source]) ++ Image.Record.mk key ptr :: shifted).
Proof.
  intros Hready (Hsplit & Hshifted & _ & _) Hsource Hstep.
  pose proof (insert_ready_pairs _ _ _ _ _ _ Hready) as Hpairs. (* pose proof uses insert_ready_pairs, which shows that the prepared image's original records are exactly the old state's valid pairs *)
  apply insert_step_success_iff in Hstep as (Hwf & _ & _ & _ & _ & _ & ->). (* apply uses insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
  destruct Hwf as (_ & _ & _ & Hsorted & _).
  rewrite Hpairs Hsplit -app_assoc map_map map_app /= in Hsorted.
  assert (Hprefix : Forall (fun pair => (uint.Z (fst pair) <= uint.Z key)%Z)
    (map record_pair (prefix ++ [source]))).
  {
    apply (proj1 (List.Forall_map (fun pair : w64 * loc => uint.Z (fst pair))
      (fun k => (k <= uint.Z key)%Z) _)).
    rewrite map_map map_app /=.
    exact (sorted_prefix_below_key _ _ _ _ Hsorted Hsource).
  }
  assert (Hsuffix : Forall (fun pair => (uint.Z key < uint.Z (fst pair))%Z) (map record_pair shifted)).
  { rewrite List.Forall_map. exact Hshifted. }
  cbn [node_state_with_valid_pair_values node_valid_pairs].
  rewrite Hpairs Hsplit !(map_app record_pair (prefix ++ [source])) /=.
  by rewrite (insert_spec_at_partition _ _ _ _ Hprefix Hsuffix).
Qed.

(** the count remains one behind the published image until the generated
    count increment. The sentinel is already at the new count *)
Definition insert_published (new : State) header records : Prop := (* describe the image after publication, with the new contents recoverable and the count still to be incremented *)
  recoverable_node_image new header records /\
  sint.Z (word.add header.(Image.Node.Cnt') (W64 1)) = Z.of_nat (length new.(node_valid_pairs)) /\
  (exists sentinel, nth_error records (length new.(node_valid_pairs)) = Some sentinel /\
     sentinel.(Image.Record.Ptr') = null) /\
  header.(Image.Node.LeftmostPtr') ≠ null /\
  sint.Z header.(Image.Node.Records').(slice.len) = Z.of_nat (length records).

Local Lemma insert_published_from_layout old new header original prefix suffix sentinel next unused key ptr : (* {an insert-ready layout split at the insertion position and a recoverable new image with the specified pairs} published-image conditions {the new sentinel and one-short count are ready for the final increment} *)
  insert_ready old header original sentinel next unused ->
  original = prefix ++ suffix ->
  new.(node_valid_pairs) = map record_pair (prefix ++ Image.Record.mk key ptr :: suffix) ->
  recoverable_node_image new header (prefix ++ Image.Record.mk key ptr :: suffix ++ next :: unused) ->
  insert_published new header (prefix ++ Image.Record.mk key ptr :: suffix ++ next :: unused).
Proof.
  intros (Hrecover & Hroom & _ & Hcount & _ & Hnil & _ & _ & Hmarker & Hslice)
    Hsplit Hnew Hpublished.
  assert (Hnewsize : length new.(node_valid_pairs) = S (length original)).
  { rewrite Hnew length_map Hsplit !length_app /=. lia. }
  unfold insert_published.
  split; first exact Hpublished.
  split.
  - pose proof Hrecover as ((Haddr & Hcap & Hused & Hsorted & Hnonnull & Hunique) & _).
    rewrite Hnewsize. word.
  - split.
    + exists next. split; last exact Hnil.
      change (nth_error (prefix ++ (Image.Record.mk key ptr :: suffix) ++ next :: unused)
        (length new.(node_valid_pairs)) = Some next).
      rewrite (app_assoc prefix (Image.Record.mk key ptr :: suffix) (next :: unused)).
      rewrite nth_error_app2; last (rewrite Hnew length_map; lia). (* rewrite locates the new nil sentinel by indexing into the suffix past the published entries *)
      rewrite Hnew length_map Nat.sub_diag. reflexivity.
    + split; first exact Hmarker.
      rewrite Hslice Hsplit !length_app /= length_app /=. lia.
Qed.

Section InsertFound. (* prove how the loop branch publishes a record at the position it found *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection FoundSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "FoundSemantics". (* use the named assumptions as the default for proofs in this section *)

Definition insert_for_published node_param key_param ptr_param inserted_param (* describe the resources after in-loop publication, including the true inserted flag and the published image *)
    (addr : loc) (key : w64) (ptr : loc) new header : iProp Σ :=
  (∃ records, node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗ inserted_param ↦ true ∗
    owns_write_image addr (write_image header records) ∗ ⌜insert_published new header records⌝)%I.

(** the branch contract covers the code from the first pointer copy through [inserted = true] and [break]. [new] is fixed by [insert_step] *)
Lemma wp_FASTInsert_found_body node_param key_param ptr_param inserted_param i_param addr (* {owned loop-head layout at a found position, a legal successful insert, and a pointer distinct from the marker} generated found-position branch {publishes the new pair, sets the inserted flag, and returns the published image} *)
    old new header original prefix source shifted sentinel next unused (key i : w64) (ptr : loc) :
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ->
  (uint.Z source.(Image.Record.Key') <= uint.Z key)%Z ->
  insert_step addr key ptr old true new ->
  ptr ≠ header.(Image.Node.LeftmostPtr') ->
  let before := write_image header (insert_loop_records (prefix ++ [source]) shifted sentinel next unused) in
  {{{ is_pkg_init atomic ∗
      insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i ∗
      owns_write_image addr before }}}
    FASTInsert_found_body node_param key_param ptr_param inserted_param i_param
  {{{ RET break_val; insert_for_published node_param key_param ptr_param inserted_param addr key ptr new header }}}.
Proof.
  intros Hready Hhead Hsource_key Hstep Hmarker_fresh before.
  destruct (insert_loop_ready_bounds _ _ _ _ _ _ _ _ _ _ Hready Hhead) as (_ & Hnext & Hlen). (* destruct uses insert_loop_ready_bounds to derive the loop index and destination bounds from the prepared layout and loop invariant *)
  pose proof Hhead as (Hsplit & _ & Hindex & Hbefore).
  assert (Hi : sint.Z i = Z.of_nat (length prefix)).
  { rewrite length_app /= in Hindex. lia. }
  assert (Hplus : length (prefix ++ [source]) = S (length prefix)).
  { rewrite length_app /=. lia. }
  pose proof (insert_loop_publish_pairs _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hready Hhead Hsource_key Hstep) as Hnew. (* pose proof uses insert_loop_publish_pairs, which shows that if the loop has found the insertion position, placing the new record there gives the required abstract pairs *)
  pose proof (insert_step_preserves_state_wf _ _ _ _ _ _ Hstep) as Hwf_new.
  apply insert_step_success_iff in Hstep as (_ & _ & _ & Hptr & Hfresh & _ & Hnew_state). (* apply uses insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
  assert (Hcap : new.(node_capacity) = old.(node_capacity)) by (rewrite Hnew_state; reflexivity).
  pose proof (insert_ready_pairs _ _ _ _ _ _ Hready) as Hpairs. (* pose proof uses insert_ready_pairs, which shows that the prepared image's original records are exactly the old state's valid pairs *)
  pose proof Hready as (_ & _ & _ & _ & _ & Hnil & Hnonnull & Hunique & _).
  rewrite Hsplit in Hnonnull, Hunique.
  assert (Hptr_fresh : ptr ∉ (header.(Image.Node.LeftmostPtr') ::
    map Image.Record.Ptr' ((prefix ++ [source]) ++ shifted))).
  {
    intros [Hmarker | Hin]%elem_of_cons; first by apply Hmarker_fresh.
    apply Hfresh. rewrite Hpairs map_map Hsplit.
    by apply list_elem_of_In.
  }
  assert (Hsource : source.(Image.Record.Ptr') ≠ null).
  { exact (proj1 (insert_loop_active_pointer _ _ _ _ _ _ _ _ _ Hready Hsplit)). }
  assert (Hlookup : before.(image_records) !! length prefix = Some source).
  { subst before. cbn [write_image image_records]. unfold insert_loop_records.
    rewrite <- app_assoc. by apply list_lookup_middle. } (* apply uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
  set (masked := masked_key_image header (prefix ++ [source]) (shifted ++ next :: unused)
    source.(Image.Record.Ptr') (hd sentinel shifted).(Image.Record.Key')).
  set (key_written := masked_key_image header (prefix ++ [source]) (shifted ++ next :: unused)
    source.(Image.Record.Ptr') key).
  assert (Hmasked : recoverable_node_image old header masked.(image_records)).
  { exact (insert_loop_masked_image _ _ _ _ _ _ _ _ _ _ _ Hready Hhead). }
  assert (Hmasked_write : apply_node_write before
    (WriteRecordPointer (length (prefix ++ [source])) source.(Image.Record.Ptr')) = Some masked).
  { subst before masked. unfold insert_loop_records, masked_key_image.
    destruct (hd sentinel shifted); apply apply_node_write_pointer_at_split. } (* apply uses apply_node_write_pointer_at_split for the pointer update at the slot after the unchanged prefix *)
  assert (Hbounds : insert_store_bounds InsertLoopCopyPointer before (length prefix) i).
  { cbn [insert_store_bounds before write_image image_node]. rewrite <- Hplus. auto. }
  assert (Hpointer_event : insert_store_event InsertLoopCopyPointer before (length prefix) key ptr =
    Some (WriteRecordPointer (length (prefix ++ [source])) source.(Image.Record.Ptr'))).
  { cbn [insert_store_event]. by rewrite Hlookup Hplus. }
  iIntros (Φ) "(#Hatomic & (Hnode & Hkey & Hptr & Hinserted & Hindex) & Himage) HΦ".
  rewrite /FASTInsert_found_body /subst_insert_loop /insert_found_code /=.
  wp_bind (insert_store_with_locals InsertLoopCopyPointer node_param i_param key_param ptr_param). (* wp_bind isolates the loop store copying a pointer to the destination slot so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_store_old_or_new InsertLoopCopyPointer node_param i_param key_param ptr_param addr (* iApply uses wp_FASTInsert_store_old_or_new to lift an old-or-new image guarantee from a modeled write to the corresponding generated store *)
    (length prefix) i key ptr old new before _ masked Hbounds Hpointer_event Hmasked_write
    (or_introl Hbefore) (or_introl Hmasked) with "[$Hatomic $Himage Hnode Hindex]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hindex) & Himage & %Hpointer_images)".
  wp_pures.
  wp_apply (wp_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_insert_fence for the modeled fence step with no change to the owned image *)
  wp_pures.
  assert (Hkey_bounds : insert_store_bounds InsertLoopKey masked (length prefix) i) by exact Hbounds.
  assert (Hkey_event : insert_store_event InsertLoopKey masked (length prefix) key ptr =
    Some (WriteRecordKey (length (prefix ++ [source])) key)).
  { cbn [insert_store_event]. by rewrite Hplus. }
  wp_bind (insert_store_with_locals InsertLoopKey node_param i_param key_param ptr_param). (* wp_bind isolates the loop store writing the new key under the mask so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_write_masked_key node_param i_param key_param ptr_param addr i key ptr (* iApply uses wp_FASTInsert_write_masked_key for the generated key store that preserves the masked layout *)
    InsertLoopKey (length prefix) old old header (prefix ++ [source]) (shifted ++ next :: unused)
    source.(Image.Record.Ptr') (hd sentinel shifted).(Image.Record.Key') key
    Hsource (insert_loop_last_pointer _ _ _) (or_introl Hmasked) Hkey_bounds Hkey_event
    with "[$Hatomic $Himage Hnode Hindex Hkey]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hindex & Hkey) & Himage & %Hkey_images)".
  assert (Hsource_last : last_pointer header.(Image.Node.LeftmostPtr') (prefix ++ [source]) =
    source.(Image.Record.Ptr')) by apply insert_loop_last_pointer.
  assert (Hkey_old : recoverable_node_image old header
    ((prefix ++ [source]) ++ Image.Record.mk key
      (last_pointer header.(Image.Node.LeftmostPtr') (prefix ++ [source])) :: shifted ++ next :: unused)).
  {
    pose proof (Hkey_images key_written (or_intror eq_refl)) as Hsafe.
    rewrite Hsource_last. destruct Hsafe as [Hsafe | Hsafe]; exact Hsafe.
  }
  wp_pures.
  wp_apply (wp_insert_fence with "[//]") --no-auto.
  wp_pures.
  set (written := write_image header ((prefix ++ [source]) ++ Image.Record.mk key
    (last_pointer header.(Image.Node.LeftmostPtr') (prefix ++ [source])) :: shifted ++ next :: unused)).
  assert (Hpublish_bounds : insert_store_bounds InsertLoopPublish written (length prefix) i) by exact Hbounds.
  assert (Hpublish_event : insert_store_event InsertLoopPublish written (length prefix) key ptr =
    Some (WriteRecordPointer (length (prefix ++ [source])) ptr)).
  { cbn [insert_store_event]. by rewrite Hplus. }
  iEval (rewrite -Hsource_last) in "Himage".
  wp_bind (insert_store_with_locals InsertLoopPublish node_param i_param key_param ptr_param). (* wp_bind isolates the loop store publishing the new pointer so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_publish node_param i_param key_param ptr_param addr i key ptr (* iApply uses wp_FASTInsert_publish for the pointer store that changes the decoded contents to the new abstract state *)
    InsertLoopPublish (length prefix) old new header (prefix ++ [source]) shifted next unused
    Hkey_old Hwf_new Hcap Hnew Hnil Hptr Hnonnull Hunique Hptr_fresh Hpublish_bounds Hpublish_event
    with "[$Hatomic $Himage Hnode Hindex Hptr]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hindex & Hptr) & Himage & %Hpublished)".
  pose proof (insert_published_from_layout _ _ _ _ _ _ _ _ _ _ _ Hready Hsplit Hnew Hpublished) as Hfinish. (* pose proof uses insert_published_from_layout to derive the published-image conditions from the updated record layout *)
  iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  wp_auto.
  rewrite Hnext decide_True; last lia.
  wp_pures.
  wp_apply (wp_insert_flush with "[//]") --no-auto. (* wp_apply uses wp_insert_flush for the modeled flush call on the selected record *)
  wp_auto.
  iApply "HΦ". unfold insert_for_published. iExists _.
  rewrite /owns_write_image. iFrame. done.
Qed.

End InsertFound.

Section InsertLoopPublish. (* combine the shift-loop proof with publication inside the loop *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection LoopPublishSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "LoopPublishSemantics". (* use the named assumptions as the default for proofs in this section *)

(** both branches of the generated loop are proved. The continuation
    receives either the front-insert layout or the published image *)
Lemma wp_FASTInsert_loop_entry_publishes node_param key_param ptr_param addr (* {owned prepared image, a legal successful insert, and the remaining continuation} generated loop entry and publication {passes either the front-insert layout or the published image to the after-loop code} *)
    old new header original sentinel next unused (key : w64) (ptr : loc) (Φ : val -> iProp Σ) :
  insert_ready old header original sentinel next unused ->
  insert_step addr key ptr old true new ->
  ptr ≠ header.(Image.Node.LeftmostPtr') ->
  is_pkg_init atomic ∗ node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗
  owns_write_image addr (write_image header (original ++ sentinel :: next :: unused)) -∗
  (∀ inserted_param i_param,
    ((∃ i, ⌜insert_loop_head old header original [] original sentinel next unused key i⌝ ∗
       insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i ∗
       owns_write_image addr (write_image header (insert_loop_records [] original sentinel next unused))) ∨
      insert_for_published node_param key_param ptr_param inserted_param addr key ptr new header) -∗
    WP FASTInsert_after_for node_param key_param ptr_param inserted_param {{ Φ }}) -∗
  WP FASTInsert_loop_entry node_param key_param ptr_param {{ Φ }}.
Proof.
  intros Hready Hstep Hfresh_marker.
  iIntros "(#Hatomic & Hnode & Hkey & Hptr & Himage) Hfinish".
  iApply (wp_FASTInsert_loop_entry_shifts node_param key_param ptr_param addr (* iApply uses wp_FASTInsert_loop_entry_shifts to initialize the loop from the prepared image and use the shift-loop contract *)
    old header original sentinel next unused key ptr
    (fun inserted_param _ =>
      insert_for_published node_param key_param ptr_param inserted_param addr key ptr new header)
    Φ Hready with "[$Hatomic $Hnode $Hkey $Hptr $Himage] [] Hfinish").
  iIntros (inserted_param i_param) "!#".
  iIntros (i prefix source shifted) "%Hbranch Hlocals Himage".
  destruct Hbranch as [Hhead Hle].
  wp_apply (wp_FASTInsert_found_body node_param key_param ptr_param inserted_param i_param addr (* wp_apply uses wp_FASTInsert_found_body to run the found-position branch to publish the pair and set the inserted flag *)
    old new header original prefix source shifted sentinel next unused key i ptr
    Hready Hhead Hle Hstep Hfresh_marker with "[$Hatomic $Hlocals $Himage]").
  iIntros "Hpublished". by iFrame.
Qed.

End InsertLoopPublish.

Local Lemma insert_front_masked_image old header original sentinel next unused : (* {the insert-ready front layout with the old state recoverable} mask the first slot {using the leftmost pointer as the mask preserves the old state} *)
  insert_ready old header original sentinel next unused ->
  recoverable_node_image old header (insert_loop_records [] original sentinel next unused) ->
  recoverable_node_image old header
    (Image.Record.mk (hd sentinel original).(Image.Record.Key') header.(Image.Node.LeftmostPtr') ::
      original ++ next :: unused).
Proof.
  intros (_ & _ & _ & _ & Hsentinel & Hnil & Hnonnull & Hunique & Hmarker & _) Himage.
  destruct original as [|[first_key first_ptr] rest].
  - exact (recoverable_node_image_mask_old_sentinel old header [] sentinel next unused
      Hmarker Hsentinel Hnil Hnonnull Hunique Himage).
  - assert (Hptr : first_ptr ≠ null).
    { intros Hnilptr. subst first_ptr. apply Hnonnull. by left. }
    assert (Hdistinct : header.(Image.Node.LeftmostPtr') ≠ first_ptr).
    { apply stdpp.list_relations.list.NoDup_cons in Hunique as [Hfresh _]. (* apply uses stdpp.list_relations.list.NoDup_cons for the fact that the head is absent from the tail, whose elements are distinct *)
      intro Heq. apply Hfresh. rewrite Heq. by left. }
    exact (recoverable_node_image_move_mask old header [] rest next unused first_key first_ptr
      Hmarker Hptr Hdistinct Hnil Hnonnull Hunique Himage).
Qed.

Local Lemma insert_front_pairs addr key ptr old new header original sentinel next unused i : (* {the loop reaches the front and the abstract insert succeeds} insert at the front {the new pair precedes all original pairs} *)
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original [] original sentinel next unused key i ->
  insert_step addr key ptr old true new ->
  new.(node_valid_pairs) = (key, ptr) :: map record_pair original.
Proof.
  intros Hready (_ & Hgreater & _ & _) Hstep.
  apply insert_step_success_iff in Hstep as (_ & _ & _ & _ & _ & _ & ->). (* apply uses insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
  cbn [node_state_with_valid_pair_values node_valid_pairs].
  rewrite (insert_ready_pairs _ _ _ _ _ _ Hready).
  apply (insert_spec_at_partition []). (* apply uses insert_spec_at_partition, which shows that inserting at a split between smaller and larger keys produces the abstract sorted insertion *)
  - constructor.
  - rewrite List.Forall_map. exact Hgreater.
Qed.

Section InsertFront. (* prove the fallback branch that inserts before all existing records *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
        {atomic_sem : atomic.Assumptions}.
Collection FrontSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "FrontSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition insert_front_code : expr := (* extract the generated front-insert branch from the post-loop code *)
  ltac:(let code := eval unfold insert_after_for_code in insert_after_for_code in
    lazymatch code with
    | App (App (Val (@exception_seq _ _)) _) (If _ ?front _) => exact front
    end).

Definition FASTInsert_front_body (node_param key_param ptr_param : loc) : expr := (* substitute the node, key, and pointer parameter locations into the front-insert branch *)
  subst_insert_loop node_param key_param ptr_param null null insert_front_code.

(** the generated front branch masks slot zero with [LeftmostPtr].
    Publishing its value leaves a recoverable new image with the
    original count, just like the branch that publishes inside the loop *)
Lemma wp_FASTInsert_front_body node_param key_param ptr_param addr (* {owned front-insert layout and a legal successful insert with a pointer distinct from the marker} generated front-insert branch {publishes the new first pair and returns ownership of the published image} *)
    old new header original sentinel next unused (key i : w64) (ptr : loc) :
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original [] original sentinel next unused key i ->
  insert_step addr key ptr old true new ->
  ptr ≠ header.(Image.Node.LeftmostPtr') ->
  let before := write_image header (insert_loop_records [] original sentinel next unused) in
  let records := Image.Record.mk key ptr :: original ++ next :: unused in
  {{{ is_pkg_init atomic ∗ node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗
      owns_write_image addr before }}}
    FASTInsert_front_body node_param key_param ptr_param
  {{{ RET execute_val; node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗
      owns_write_image addr (write_image header records) ∗ ⌜insert_published new header records⌝ }}}.
Proof.
  intros Hready Hhead Hstep Hmarker_fresh before records.
  pose proof Hhead as (_ & _ & _ & Hbefore).
  pose proof (insert_front_pairs _ _ _ _ _ _ _ _ _ _ _ Hready Hhead Hstep) as Hnew. (* pose proof uses insert_front_pairs, which shows that if the loop reaches the front, the abstract insertion puts the new pair first *)
  pose proof (insert_step_preserves_state_wf _ _ _ _ _ _ Hstep) as Hwf_new.
  apply insert_step_success_iff in Hstep as (_ & _ & _ & Hptr & Hfresh & _ & Hnew_state). (* apply uses insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
  assert (Hcap : new.(node_capacity) = old.(node_capacity)) by (rewrite Hnew_state; reflexivity).
  pose proof (insert_ready_pairs _ _ _ _ _ _ Hready) as Hpairs. (* pose proof uses insert_ready_pairs, which shows that the prepared image's original records are exactly the old state's valid pairs *)
  pose proof Hready as (_ & _ & _ & _ & _ & Hnil & Hnonnull & Hunique & Hmarker & Hlen).
  assert (Hptr_fresh : ptr ∉ (header.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' original)).
  {
    intros [Heq | Hin]%elem_of_cons; first by apply Hmarker_fresh.
    apply Hfresh. rewrite Hpairs map_map. by apply list_elem_of_In.
  }
  set (masked := masked_key_image header [] (original ++ next :: unused)
    header.(Image.Node.LeftmostPtr') (hd sentinel original).(Image.Record.Key')).
  set (key_written := masked_key_image header [] (original ++ next :: unused)
    header.(Image.Node.LeftmostPtr') key).
  assert (Hmasked : recoverable_node_image old header masked.(image_records)).
  { exact (insert_front_masked_image _ _ _ _ _ _ Hready Hbefore). }
  assert (Hmasked_write : apply_node_write before
    (WriteRecordPointer 0 header.(Image.Node.LeftmostPtr')) = Some masked).
  { subst before masked. unfold insert_loop_records, masked_key_image.
    destruct (hd sentinel original); reflexivity. }
  assert (Hbounds : insert_store_bounds InsertFrontMask before 0 i).
  { cbn [insert_store_bounds before write_image image_node]. rewrite Hlen length_app /=. lia. }
  iIntros (Φ) "(#Hatomic & Hnode & Hkey & Hptr & Himage) HΦ".
  rewrite /FASTInsert_front_body /subst_insert_loop /insert_front_code /=.
  wp_bind (insert_store_with_locals InsertFrontMask node_param null key_param ptr_param). (* wp_bind isolates the store masking the front slot with the leftmost pointer so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_store_old_or_new InsertFrontMask node_param null key_param ptr_param addr (* iApply uses wp_FASTInsert_store_old_or_new to lift an old-or-new image guarantee from a modeled write to the corresponding generated store *)
    0 i key ptr old new before _ masked Hbounds eq_refl Hmasked_write
    (or_introl Hbefore) (or_introl Hmasked) with "[$Hatomic $Himage Hnode]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & _) & Himage & %Hpointer_images)".
  wp_pures.
  wp_apply (wp_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_insert_fence for the modeled fence step with no change to the owned image *)
  wp_pures.
  wp_bind (insert_store_with_locals InsertFrontKey node_param null key_param ptr_param). (* wp_bind isolates the store writing the new key in the front slot so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_write_masked_key node_param null key_param ptr_param addr i key ptr (* iApply uses wp_FASTInsert_write_masked_key for the generated key store that preserves the masked layout *)
    InsertFrontKey 0 old old header [] (original ++ next :: unused)
    header.(Image.Node.LeftmostPtr') (hd sentinel original).(Image.Record.Key') key
    Hmarker eq_refl (or_introl Hmasked) Hbounds eq_refl with "[$Hatomic $Himage Hnode Hkey]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hkey) & Himage & %Hkey_images)".
  assert (Hkey_old : recoverable_node_image old header key_written.(image_records)).
  { pose proof (Hkey_images key_written (or_intror eq_refl)) as [Hsafe | Hsafe]; exact Hsafe. }
  wp_pures.
  wp_apply (wp_insert_fence with "[//]") --no-auto.
  wp_pures.
  wp_bind (insert_store_with_locals InsertFrontPublish node_param null key_param ptr_param). (* wp_bind isolates the store publishing the pointer in the front slot so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_publish node_param null key_param ptr_param addr i key ptr (* iApply uses wp_FASTInsert_publish for the pointer store that changes the decoded contents to the new abstract state *)
    InsertFrontPublish 0 old new header [] original next unused
    Hkey_old Hwf_new Hcap Hnew Hnil Hptr Hnonnull Hunique Hptr_fresh Hbounds eq_refl
    with "[$Hatomic $Himage Hnode Hptr]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hptr) & Himage & %Hpublished)".
  pose proof (insert_published_from_layout old new header original [] original sentinel next unused key ptr (* pose proof uses insert_published_from_layout to derive the published-image conditions from the updated record layout *)
    Hready eq_refl Hnew Hpublished) as Hfinish.
  iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  wp_auto.
  assert (Hzero : sint.Z (W64 0) = 0%Z) by reflexivity.
  rewrite Hzero decide_True; last exact (conj (Z.le_refl 0) Hbounds).
  wp_pures.
  wp_apply (wp_insert_flush with "[//]") --no-auto. (* wp_apply uses wp_insert_flush for the modeled flush call on the selected record *)
  wp_pures.
  iApply "HΦ". rewrite /owns_write_image. iFrame. done.
Qed.

End InsertFront.

Section InsertExit. (* prove the common success exit and connect it to both publication branches *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations and the Go mutex package used by this section *)
        {atomic_sem : atomic.Assumptions} {sync_sem : GoSync.Assumptions}.
Collection ExitSemantics := sem + fast_sem + atomic_sem + sync_sem. (* group the Go, FAST, atomic operation and mutex assumptions for this section *)
Local Set Default Proof Using "ExitSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition insert_exit_code : expr := (* extract the common code that runs after either insertion branch succeeds *)
  ltac:(let code := eval unfold insert_after_for_code in insert_after_for_code in
    lazymatch code with
    | App (App (Val (@exception_seq _ _)) (Rec BAnon BAnon ?rest)) (If _ _ _) => exact rest
    end).

Definition FASTInsert_success_exit (node_param : loc) : expr := (* instantiate the generated success exit with the node parameter location *)
  (exception_do (subst "node" (#node_param)%V insert_exit_code))%E.

(** the count store makes the already published image clean. The actual
    unlock then returns that clean image and the lock token to the mutex *)
Lemma wp_FASTInsert_success_exit node_param addr new header records : (* {owned published image and the held mutex} generated success exit {increments the count, restores a clean image to the mutex, and returns true} *)
  new.(node_addr) = addr ->
  insert_published new header records ->
  {{{ is_pkg_init atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗ insert_mutex addr ∗
      own_Mutex addr.[AtomicFast.Node.t, "Lock"] ∗ node_param ↦ addr ∗
      owns_write_image addr (write_image header records) }}}
    FASTInsert_success_exit node_param
  {{{ RET #true; ⌜insert_entry_image addr new (write_image (add_count header (W64 1)) records)⌝ }}}.
Proof.
  intros Haddr (Hrecover & Hcount & Hsentinel & Hmarker & Hslice).
  iIntros (Φ) "(#Hatomic & #Hsync & #Hmutex & Hlocked & Hnode & Himage) HΦ".
  rewrite /FASTInsert_success_exit /insert_exit_code /=.
  wp_bind (insert_store_with_locals InsertCount node_param null null null). (* wp_bind isolates the final count update so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_finish_count node_param null null null addr (W64 0) (W64 0) null (* iApply uses wp_FASTInsert_finish_count, which shows that the generated count update makes the published image clean *)
    new header records Hrecover Hcount Hsentinel with "[$Hatomic $Himage Hnode]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & _) & Himage & %Hclean)".
  assert (Hentry : insert_entry_image addr new (write_image (add_count header (W64 1)) records)).
  { exact (conj Haddr (conj Hclean (conj Hmarker Hslice))). }
  wp_auto.
  iEval (unfold insert_mutex) in "Hmutex".
  wp_apply (wp_Mutex__Unlock with "[$Hsync $Hmutex $Hlocked Himage]") --no-auto. (* wp_apply uses wp_Mutex__Unlock for mutex release, returning the protected resources to the mutex *)
  {
    iExists new, (write_image (add_count header (W64 1)) records).
    iFrame. done.
  }
  wp_pures. iApply "HΦ". done.
Qed.

Lemma wp_FASTInsert_after_loop node_param key_param ptr_param inserted_param i_param addr (* {held mutex and either the front-insert layout or an already published image for a legal insert} generated after-loop code {publishes at the front if needed, then restores the clean new image and returns true} *)
    old new header original sentinel next unused (key : w64) (ptr : loc) :
  insert_ready old header original sentinel next unused ->
  insert_step addr key ptr old true new ->
  ptr ≠ header.(Image.Node.LeftmostPtr') ->
  {{{ is_pkg_init atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗ insert_mutex addr ∗
      own_Mutex addr.[AtomicFast.Node.t, "Lock"] ∗
      ((∃ i, ⌜insert_loop_head old header original [] original sentinel next unused key i⌝ ∗
        insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i ∗
        owns_write_image addr (write_image header (insert_loop_records [] original sentinel next unused))) ∨
       insert_for_published node_param key_param ptr_param inserted_param addr key ptr new header) }}}
    FASTInsert_after_for node_param key_param ptr_param inserted_param
  {{{ RET #true; ⌜exists image, insert_entry_image addr new image⌝ }}}.
Proof.
  intros Hready Hstep Hfresh_marker.
  assert (Haddr : new.(node_addr) = addr).
  {
    apply insert_step_success_iff in Hstep as (_ & Haddr & _ & _ & _ & _ & ->). (* apply uses insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
    exact (eq_sym Haddr).
  }
  iIntros (Φ) "(#Hatomic & #Hsync & #Hmutex & Hlocked & Hexit) HΦ".
  rewrite /FASTInsert_after_for /subst_insert_loop /insert_after_for_code /=.
  wp_bind (if: _ then _ else _)%E. (* wp_bind isolates the next conditional, keeping its continuation separate so the surrounding code can be handled afterward *)
  set (after_front := (λ result : val,
    ⌜result = execute_val⌝ ∗ node_param ↦ addr ∗
    ∃ records, owns_write_image addr (write_image header records) ∗ ⌜insert_published new header records⌝)%I).
  iApply (wp_wand _ _ _ after_front with "[Hexit]"). (* iApply with wp_wand gives the optional front-insert branch the postcondition required by the common exit *)
  - iDestruct "Hexit" as "[(%i & %Hhead & Hlocals & Himage) | Hpublished]".
    + iDestruct "Hlocals" as "(Hnode & Hkey & Hptr & Hinserted & Hindex)".
      wp_pures. wp_load. wp_pures.
      iApply (wp_FASTInsert_front_body node_param key_param ptr_param addr old new header (* iApply uses wp_FASTInsert_front_body to run front insertion and show that it publishes the new first pair *)
        original sentinel next unused key i ptr Hready Hhead Hstep Hfresh_marker
        with "[$Hatomic $Hnode $Hkey $Hptr $Himage]").
      iNext. iIntros "(Hnode & Hkey & Hptr & Himage & %Hpublished)".
      subst after_front. iSplit; first done. iFrame "Hnode". iExists _. iFrame. done.
    + iDestruct "Hpublished" as (records) "(Hnode & Hkey & Hptr & Hinserted & Himage & %Hpublished)".
      wp_pures. wp_load. wp_pures.
      subst after_front. iSplit; first done. iFrame "Hnode". iExists records. iFrame. done.
  - iIntros (result) "(-> & Hnode & %records & Himage & %Hpublished)".
    do 3 wp_pure.
    iApply (wp_FASTInsert_success_exit node_param addr new header records Haddr Hpublished (* iApply uses wp_FASTInsert_success_exit, which shows that increment the count, restore the clean image to the mutex, and return true *)
      with "[$Hatomic $Hsync $Hmutex $Hlocked $Hnode $Himage]").
    iNext. iIntros "%Hclean". iApply "HΦ". iPureIntro. by eexists.
Qed.

(** the capacity-available continuation of [wp_FASTInsert_entry].
    Both possible loop exits are handled through the generated return *)
Lemma wp_FASTInsert_success_remainder node_param key_param ptr_param addr (* {held mutex, owned insert-ready image, and a legal successful insert with a pointer distinct from the marker} generated successful remainder {publishes the pair, restores the clean new image, and returns true} *)
    old new header original sentinel next unused (key : w64) (ptr : loc) :
  insert_ready old header original sentinel next unused ->
  insert_step addr key ptr old true new ->
  ptr ≠ header.(Image.Node.LeftmostPtr') ->
  {{{ is_pkg_init atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗ insert_mutex addr ∗
      own_Mutex addr.[AtomicFast.Node.t, "Lock"] ∗
      node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗
      owns_write_image addr (write_image header (original ++ sentinel :: next :: unused)) }}}
    FASTInsert_loop_entry node_param key_param ptr_param
  {{{ RET #true; ⌜exists image, insert_entry_image addr new image⌝ }}}.
Proof.
  intros Hready Hstep Hfresh_marker.
  iIntros (Φ) "(#Hatomic & #Hsync & #Hmutex & Hlocked & Hnode & Hkey & Hptr & Himage) HΦ".
  iApply (wp_FASTInsert_loop_entry_publishes node_param key_param ptr_param addr (* iApply uses wp_FASTInsert_loop_entry_publishes to run the loop from its prepared entry and account for whether it publishes inside the loop *)
    old new header original sentinel next unused key ptr Φ Hready Hstep Hfresh_marker
    with "[$Hatomic $Hnode $Hkey $Hptr $Himage]").
  iIntros (inserted_param i_param) "Hexit".
  iApply (wp_FASTInsert_after_loop node_param key_param ptr_param inserted_param i_param addr (* iApply uses wp_FASTInsert_after_loop, which shows that complete insertion after the loop by finishing the published image or first inserting at the front *)
    old new header original sentinel next unused key ptr Hready Hstep Hfresh_marker
    with "[$Hatomic $Hsync $Hmutex $Hlocked $Hexit] HΦ").
Qed.

End InsertExit.

From iris.base_logic.lib Require Import ghost_var. (* use proof-only variables whose ownership can be shared *)

Definition insert_input_fresh (old : State) (marker : loc) (key : w64) (ptr : loc) : Prop := (* require an absent key and a non-nil pointer distinct from all existing pointers and the marker *)
  search_spec old.(node_valid_pairs) key = None /\
  ptr ≠ null /\
  ~ In ptr (map snd old.(node_valid_pairs)) /\
  ptr ≠ marker.

Section InsertLockAgreement. (* use the caller's and mutex's ownership shares to identify the state at lock acquisition *)
Context `{hG : heapGS Σ, !ffi_semantics _ _, !ghost_varG Σ State}. (* assume a Goose heap model, external call semantics, and proof-only variables for the abstract state *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} {sync_sem : GoSync.Assumptions}. (* assume the Go and generated FAST semantics, with the Go mutex package used by this section *)
Collection LockAgreementSemantics := sem + fast_sem + sync_sem. (* group the Go, FAST and mutex assumptions for this section *)
Local Set Default Proof Using "LockAgreementSemantics". (* use the named assumptions as the default for proofs in this section *)

(** one half of the abstract state is protected by the Go mutex. The
    caller's half says which state its precondition is about *)
Definition insert_state_mutex_body addr γ marker : iProp Σ := (* the mutex protects a clean node image and half of the proof-only state token *)
  (∃ current image,
    ⌜insert_entry_image addr current image ∧ image.(image_node).(Image.Node.LeftmostPtr') = marker⌝ ∗
    owns_write_image addr image ∗ ghost_var γ (1/2) current)%I.

Definition insert_state_mutex addr γ marker : iProp Σ := (* connect the node's mutex to the image and abstract state it protects *)
  is_Mutex addr.[AtomicFast.Node.t, "Lock"] (insert_state_mutex_body addr γ marker).

Lemma init_insert_state_mutex E addr old image : (* {an owned entry image and an uninitialized mutex cell} initialize the insert-state mutex {the mutex protects the clean image and half the state token, with the other half returned to the caller} *)
  insert_entry_image addr old image ->
  let marker := image.(image_node).(Image.Node.LeftmostPtr') in
  addr.[AtomicFast.Node.t, "Lock"] ↦ (zero_val GoSync.Mutex.t) -∗
  owns_write_image addr image ={E}=∗
  ∃ γ, insert_state_mutex addr γ marker ∗ ghost_var γ (1/2) old.
Proof.
  intros Hentry marker.
  iIntros "Hlock Himage".
  iMod (ghost_var_alloc old) as (γ) "[Hcaller Hprotected]". (* iMod allocates the initial abstract state token and provides its two shares *)
  iMod (init_Mutex (insert_state_mutex_body addr γ marker) with "Hlock [Himage Hprotected]") as "#Hmutex". (* iMod initializes the Go mutex with the resources it will protect *)
  { iNext. iExists old, image. iFrame. iPureIntro. by split. }
  iModIntro. iExists γ. rewrite /insert_state_mutex. by iFrame.
Qed.

Local Definition insert_after_lock_code : expr := (* extract the generated insert code immediately after lock acquisition *)
  ltac:(let code := eval unfold AtomicFast.FASTInsertⁱᵐᵖˡ in AtomicFast.FASTInsertⁱᵐᵖˡ in
    lazymatch code with
    | context[App (App (Val (@exception_seq _ _))
        (Rec BAnon BAnon (App (Rec BAnon (BNamed "sibling") ?rest) ?init))) _] =>
        exact (App (Rec BAnon (BNamed "sibling") rest) init)
    end).

Definition FASTInsert_after_lock (node_param key_param ptr_param : loc) : expr := (* instantiate the code after lock acquisition with the current parameter locations *)
  (exception_do (subst "node" (#node_param)%V
    (subst "key" (#key_param)%V (subst "ptr" (#ptr_param)%V insert_after_lock_code))))%E.

(** the next code in the actual insert receives a clean image of the same
    [old] state that the caller supplied. Both ghost halves are available
    while the writer holds the lock, so the exit proof can later update
    them together and return one half to the mutex *)
Lemma wp_FASTInsert_lock_fresh addr γ marker old (key : w64) (ptr : loc) (Φ : val -> iProp Σ) : (* {fresh inputs, the insert mutex, and the caller's share of the old state} generated lock-acquisition prefix {the locked image represents that old state and the continuation receives ownership and both state shares} *)
  insert_input_fresh old marker key ptr ->
  is_pkg_init New.code.sync.pkg_id.sync ∗ insert_state_mutex addr γ marker ∗ ghost_var γ (1/2) old -∗
  (∀ (node_param key_param ptr_param : loc) image,
    ⌜insert_entry_image addr old image ∧
      image.(image_node).(Image.Node.LeftmostPtr') = marker ∧
      insert_input_fresh old image.(image_node).(Image.Node.LeftmostPtr') key ptr⌝ -∗
    own_Mutex addr.[AtomicFast.Node.t, "Lock"] -∗
    ghost_var γ 1 old -∗
    node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr -∗
    owns_write_image addr image -∗
    WP FASTInsert_after_lock node_param key_param ptr_param {{ Φ }}) -∗
  WP @! AtomicFast.FASTInsert #addr #key #ptr {{ Φ }}.
Proof.
  intros Hfresh.
  iIntros "(#Hsync & #Hmutex & Hcaller) Hcontinue".
  wp_func_call. wp_call. wp_auto.
  iEval (unfold insert_state_mutex) in "Hmutex".
  wp_apply (wp_Mutex__Lock with "[$Hsync $Hmutex]") as "(Hlocked & Hentry)" --no-auto. (* wp_apply uses wp_Mutex__Lock for mutex acquisition, obtaining the lock token and the resources it protects *)
  iDestruct "Hentry" as (current image) "(%Hentry & Himage & Hprotected)".
  iDestruct (ghost_var_agree with "Hcaller Hprotected") as %Hagree. (* iDestruct uses ghost_var_agree for agreement of two shares of the same proof-only variable *)
  subst current.
  destruct Hentry as [Hclean Hmarker].
  iCombine "Hcaller Hprotected" as "Hstate".
  iSpecialize ("Hcontinue" $! node_ptr key_ptr ptr_ptr image with
    "[] Hlocked Hstate [$node $key $ptr] Himage").
  { iPureIntro. split; first exact Hclean. split; first exact Hmarker. by rewrite Hmarker. }
  do 4 wp_pure.
  iExact "Hcontinue".
Qed.

End InsertLockAgreement.

Section InsertReturn. (* prove the complete insert return contract with an updated caller state token *)
Context `{hG : heapGS Σ, !ffi_semantics _ _, !ghost_varG Σ State}. (* assume a Goose heap model, external call semantics, and proof-only variables for the abstract state *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations and the Go mutex package used by this section *)
        {atomic_sem : atomic.Assumptions} {sync_sem : GoSync.Assumptions}.
Collection ReturnSemantics := sem + fast_sem + atomic_sem + sync_sem. (* group the Go, FAST, atomic operation and mutex assumptions for this section *)
Local Set Default Proof Using "ReturnSemantics". (* use the named assumptions as the default for proofs in this section *)

(** the unlock rule returns one half of the final state to the mutex and the other to the caller. Both branches of the complete insert use this rule *)
Local Lemma wp_insert_state_unlock addr γ marker state image : (* {held mutex, clean image with the same marker, and both shares of the current state token} mutex unlock {returns the image and one state share to the mutex and retains the caller's share} *)
  insert_entry_image addr state image ->
  image.(image_node).(Image.Node.LeftmostPtr') = marker ->
  {{{ is_pkg_init New.code.sync.pkg_id.sync ∗ insert_state_mutex addr γ marker ∗
      own_Mutex addr.[AtomicFast.Node.t, "Lock"] ∗
      ghost_var γ 1 state ∗ owns_write_image addr image }}}
    addr.[AtomicFast.Node.t, "Lock"] @! (go.PointerType GoSync.Mutex) @! "Unlock" #()
  {{{ RET #(); ghost_var γ (1/2) state }}}.
Proof.
  intros Himage Hmarker.
  iIntros (Φ) "(#Hsync & #Hmutex & Hlocked & Hstate & Himage) HΦ".
  iEval (rewrite -Qp.half_half) in "Hstate".
  iDestruct (ghost_var_split with "Hstate") as "[Hcaller Hprotected]".
  iEval (unfold insert_state_mutex) in "Hmutex".
  wp_apply (wp_Mutex__Unlock with "[$Hsync $Hmutex $Hlocked Himage Hprotected]") --no-auto. (* wp_apply uses wp_Mutex__Unlock for mutex release, returning the protected resources to the mutex *)
  { iExists state, image. iFrame. done. } (* iExists supplies the concrete state or image that witnesses the postcondition *)
  iApply "HΦ". iExact "Hcaller".
Qed.

Local Lemma wp_FASTInsert_success_exit_state node_param addr γ marker (old new : State) header records : (* {owned published image, held state mutex, and both shares of the old state token} generated success exit {cleans the image, updates the state token, unlocks, and returns true with the caller's new share} *)
  new.(node_addr) = addr ->
  header.(Image.Node.LeftmostPtr') = marker ->
  insert_published new header records ->
  {{{ is_pkg_init atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗ insert_state_mutex addr γ marker ∗
      own_Mutex addr.[AtomicFast.Node.t, "Lock"] ∗ ghost_var γ 1 old ∗
      node_param ↦ addr ∗ owns_write_image addr (write_image header records) }}}
    FASTInsert_success_exit node_param
  {{{ RET #true; ghost_var γ (1/2) new ∗
      ⌜insert_entry_image addr new (write_image (add_count header (W64 1)) records) ∧
        (add_count header (W64 1)).(Image.Node.LeftmostPtr') = marker⌝ }}}.
Proof.
  intros Haddr Hmarker (Hrecover & Hcount & Hsentinel & Hnonnull & Hslice).
  iIntros (Φ) "(#Hatomic & #Hsync & #Hmutex & Hlocked & Hstate & Hnode & Himage) HΦ".
  rewrite /FASTInsert_success_exit /insert_exit_code /=.
  wp_bind (insert_store_with_locals InsertCount node_param null null null). (* wp_bind isolates the final count update so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_finish_count node_param null null null addr (W64 0) (W64 0) null (* iApply uses wp_FASTInsert_finish_count, which shows that the generated count update makes the published image clean *)
    new header records Hrecover Hcount Hsentinel with "[$Hatomic $Himage Hnode]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & _) & Himage & %Hclean)".
  set (finished := write_image (add_count header (W64 1)) records).
  assert (Hentry : insert_entry_image addr new finished).
  { exact (conj Haddr (conj Hclean (conj Hnonnull Hslice))). }
  iMod (ghost_var_update new with "Hstate") as "Hstate". (* iMod changes the proof-only state token to the abstract state after the insertion *)
  wp_auto.
  wp_apply (wp_insert_state_unlock addr γ marker new finished Hentry Hmarker (* wp_apply uses wp_insert_state_unlock to return a clean image and one state-token share to the mutex, keeping the other share for the caller *)
    with "[$Hsync $Hmutex $Hlocked $Hstate $Himage]") as "Hcaller" --no-auto.
  wp_pures. iApply "HΦ". iFrame. done.
Qed.

Local Lemma wp_FASTInsert_after_loop_state node_param key_param ptr_param inserted_param i_param addr γ marker (* {a legal successful insert, held state mutex, and either a front-insert layout or a published image} generated after-loop code {finishes the clean new state and returns true with the caller's updated share} *)
    old new header original sentinel next unused (key : w64) (ptr : loc) :
  insert_ready old header original sentinel next unused ->
  insert_step addr key ptr old true new ->
  ptr ≠ header.(Image.Node.LeftmostPtr') ->
  header.(Image.Node.LeftmostPtr') = marker ->
  {{{ is_pkg_init atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗ insert_state_mutex addr γ marker ∗
      own_Mutex addr.[AtomicFast.Node.t, "Lock"] ∗ ghost_var γ 1 old ∗
      ((∃ i, ⌜insert_loop_head old header original [] original sentinel next unused key i⌝ ∗
        insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i ∗
        owns_write_image addr (write_image header (insert_loop_records [] original sentinel next unused))) ∨
       insert_for_published node_param key_param ptr_param inserted_param addr key ptr new header) }}}
    FASTInsert_after_for node_param key_param ptr_param inserted_param
  {{{ image, RET #true; ghost_var γ (1/2) new ∗
      ⌜insert_entry_image addr new image ∧ image.(image_node).(Image.Node.LeftmostPtr') = marker⌝ }}}.
Proof.
  intros Hready Hstep Hfresh_marker Hmarker.
  assert (Haddr : new.(node_addr) = addr).
  {
    apply insert_step_success_iff in Hstep as (_ & Haddr & _ & _ & _ & _ & ->). (* apply uses insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
    exact (eq_sym Haddr).
  }
  iIntros (Φ) "(#Hatomic & #Hsync & #Hmutex & Hlocked & Hstate & Hexit) HΦ".
  rewrite /FASTInsert_after_for /subst_insert_loop /insert_after_for_code /=.
  wp_bind (if: _ then _ else _)%E. (* wp_bind isolates the next conditional, keeping its continuation separate so the surrounding code can be handled afterward *)
  set (after_front := (λ result : val,
    ⌜result = execute_val⌝ ∗ node_param ↦ addr ∗
    ∃ records, owns_write_image addr (write_image header records) ∗ ⌜insert_published new header records⌝)%I).
  iApply (wp_wand _ _ _ after_front with "[Hexit]"). (* iApply with wp_wand gives the optional front-insert branch the postcondition required by the common exit *)
  - iDestruct "Hexit" as "[(%i & %Hhead & Hlocals & Himage) | Hpublished]".
    + iDestruct "Hlocals" as "(Hnode & Hkey & Hptr & Hinserted & Hindex)".
      wp_pures. wp_load. wp_pures.
      iApply (wp_FASTInsert_front_body node_param key_param ptr_param addr old new header (* iApply uses wp_FASTInsert_front_body to run front insertion and show that it publishes the new first pair *)
        original sentinel next unused key i ptr Hready Hhead Hstep Hfresh_marker
        with "[$Hatomic $Hnode $Hkey $Hptr $Himage]").
      iNext. iIntros "(Hnode & Hkey & Hptr & Himage & %Hpublished)".
      subst after_front. iSplit; first done. iFrame "Hnode". iExists _. iFrame. done.
    + iDestruct "Hpublished" as (records) "(Hnode & Hkey & Hptr & Hinserted & Himage & %Hpublished)".
      wp_pures. wp_load. wp_pures.
      subst after_front. iSplit; first done. iFrame "Hnode". iExists records. iFrame. done.
  - iIntros (result) "(-> & Hnode & %records & Himage & %Hpublished)".
    do 3 wp_pure.
    iApply (wp_FASTInsert_success_exit_state node_param addr γ marker old new header records (* iApply uses wp_FASTInsert_success_exit_state, which shows that complete the successful return and update the abstract state token to the inserted state *)
      Haddr Hmarker Hpublished with "[$Hatomic $Hsync $Hmutex $Hlocked $Hstate $Hnode $Himage]").
    iNext. iIntros "Hreturned".
    iApply ("HΦ" $! (write_image (add_count header (W64 1)) records) with "Hreturned").
Qed.

(** the generated call restores a clean image when it releases the
    mutex and returns the caller's share of the resulting abstract state *)
Lemma wp_FASTInsert addr γ marker old (key : w64) (ptr : loc) : (* {fresh key and pointer, initialized packages, the insert mutex, and the caller's old-state share} FASTInsert {returns the legal insert result and the caller's share of the resulting state, with a clean image and the same marker} *)
  insert_input_fresh old marker key ptr ->
  {{{ is_pkg_init atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗ insert_state_mutex addr γ marker ∗
      ghost_var γ (1/2) old }}}
    @! AtomicFast.FASTInsert #addr #key #ptr
  {{{ (ok : bool) new image, RET #ok; ghost_var γ (1/2) new ∗
      ⌜insert_step addr key ptr old ok new ∧ insert_entry_image addr new image ∧
        image.(image_node).(Image.Node.LeftmostPtr') = marker⌝ }}}.
Proof.
  intros Hfresh.
  iIntros (Φ) "(#Hatomic & #Hsync & #Hmutex & Hcaller) HΦ".
  iApply (wp_FASTInsert_lock_fresh addr γ marker old key ptr Φ Hfresh (* iApply uses wp_FASTInsert_lock_fresh for mutex acquisition and agreement with the caller’s initial abstract state *)
    with "[$Hsync $Hmutex $Hcaller]").
  iIntros (node_ptr key_ptr ptr_ptr [header records]) "%Hmatched Hlocked Hstate (node & key & ptr) Himage".
  destruct Hmatched as (Hentry & Hheader_marker & Hfresh_locked).
  pose proof Hentry as (Haddr & Hclean & Hmarker & Hslice).
  cbn [image_node image_records] in Hclean, Hmarker, Hslice, Hheader_marker, Hfresh_locked.
  destruct Hfresh_locked as (Hkeyfresh & Hptrnonnull & Hptrfresh & Hptr_marker).
  pose proof Hclean as ((Hwf & Hsibling & Hcapacity & Hlength & _) & Hcount & _).
  pose proof Hwf as (_ & Hcapbounds & Hused & _).
  rewrite /FASTInsert_after_lock /insert_after_lock_code /=.
  iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
  rewrite Hsibling.
  wp_auto.
  destruct (bool_decide_reflect (* destruct turns the generated Boolean branch test into pure hypotheses for its two outcomes *)
    (sint.Z header.(Image.Node.Cnt') < sint.Z header.(Image.Node.NodeCapacity'))%Z)
    as [Hroom | Hfullcount].
  - wp_pure.
    wp_bind (if: Convert go.untyped_bool go.bool _ then _ else _)%E. (* wp_bind isolates the generated conditional before the next insert step so the surrounding code can be handled afterward *)
    set (at_join := (λ result : val, ⌜result = execute_val⌝ ∗ node_ptr ↦ addr ∗
      ∃ updated, ⌜updated = header ∨ updated = add_direction header (W64 1)⌝ ∗
      owns_write_image addr (write_image updated records))%I).
    iApply (wp_wand _ _ _ at_join with "[node Hrecords Hleft Hsibling Hcount Hcapacity Hdirection Hslots]"). (* iApply with wp_wand connects the established WP to the postcondition expected by the surrounding code *)
    + wp_auto.
      case_bool_decide as Hodd. (* case_bool_decide splits the Boolean test and introduces its corresponding fact in each branch *)
      * wp_auto. case_bool_decide as Hmax.
        -- wp_pures. subst at_join. iSplit; first done. iFrame "node".
           iExists header. iSplit; first by iPureIntro; left.
           rewrite /owns_write_image /owns_node_fields /= Hsibling. iFrame.
        -- wp_pures.
           iAssert (owns_write_image addr (write_image header records)) with "[-node]" as "Himage". (* iAssert packages ownership of the individual header and record fields into the image resource *)
           { rewrite /owns_write_image /owns_node_fields /= Hsibling. iFrame. }
           wp_bind (insert_store_with_locals InsertDirection node_ptr null key_ptr ptr_ptr). (* wp_bind isolates the direction counter update so the surrounding code can be handled afterward *)
           iApply (wp_FASTInsert_add_direction node_ptr null key_ptr ptr_ptr addr (W64 0) key ptr (* iApply uses wp_FASTInsert_add_direction for the generated direction increment, preserving the decoded contents *)
             old header records (proj1 Hclean) with "[$Hatomic node Himage]").
           { rewrite /insert_store_locals /=. by iFrame. }
           iNext. iIntros "([Hnode _] & Himage & %Hsafe)".
           wp_pures. subst at_join. iSplit; first done. iFrame "Hnode".
           iExists (add_direction header (W64 1)). iSplit; first by iPureIntro; right.
           iFrame.
      * wp_pures. subst at_join. iSplit; first done. iFrame "node".
        iExists header. iSplit; first by iPureIntro; left.
        rewrite /owns_write_image /owns_node_fields /= Hsibling. iFrame.
    + iIntros (result) "(-> & Hnode & %updated & %Hupdated & Himage)".
      wp_pures.
      assert (Hroom_nat : (length old.(node_valid_pairs) < old.(node_capacity))%nat) by lia.
      destruct (clean_entry_layout old header records Hclean)
        as (entries & sentinel & unused & -> & Hentries & Hnil & Hnonnull & Hunique).
      destruct (prepare_insert_has_spare old header entries sentinel unused (proj1 Hclean) Hentries Hroom_nat)
        as (spare & unused' & ->).
      assert (Hsafe : recoverable_node_image old updated (entries ++ sentinel :: spare :: unused')).
      { destruct Hupdated as [-> | ->]; [exact (proj1 Hclean) | by apply recoverable_node_image_add_direction, Hclean]. } (* apply uses recoverable_node_image_add_direction for recoverability after changing just the direction field *)
      assert (Hsame : updated.(Image.Node.Cnt') = header.(Image.Node.Cnt') ∧
        updated.(Image.Node.Records') = header.(Image.Node.Records') ∧
        updated.(Image.Node.LeftmostPtr') = header.(Image.Node.LeftmostPtr')).
      { destruct Hupdated as [-> | ->]; done. }
      destruct Hsame as (Hcnt_eq & Hrec_eq & Hleft_eq).
      assert (Hnext_count : sint.Z (word.add updated.(Image.Node.Cnt') (W64 1)) = Z.of_nat (S (length entries))).
      { rewrite Hcnt_eq. rewrite Hentries. word. }
      assert (Hbounds : insert_store_bounds InsertSentinel
        (write_image updated (entries ++ sentinel :: spare :: unused')) (length entries) (W64 0)).
      { cbn [insert_store_bounds write_image image_node]. rewrite Hrec_eq.
        split; [rewrite Hcnt_eq Hcount Hentries; reflexivity | split; first exact Hnext_count].
        rewrite Hslice length_app /=. lia. }
      assert (Hunique' : NoDup (updated.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' entries))
        by now rewrite Hleft_eq.
      wp_bind (insert_store_with_locals InsertSentinel node_ptr null key_ptr ptr_ptr). (* wp_bind isolates the store preparing the next sentinel so the surrounding code can be handled afterward *)
      iApply (wp_FASTInsert_prepare_sentinel node_ptr null key_ptr ptr_ptr addr (W64 0) key ptr (* iApply uses wp_FASTInsert_prepare_sentinel for the generated store preparing the next nil sentinel *)
        old updated entries sentinel spare unused' Hnil Hnonnull Hunique' Hsafe Hbounds with
        "[$Hatomic Hnode Himage]").
      { rewrite /insert_store_locals /=. by iFrame. }
      iNext. iIntros "([Hnode _] & Himage & %Hprepared)".
      wp_pures.
      wp_apply (wp_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_insert_fence for the modeled fence step with no change to the owned image *)
      iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
      iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
      wp_auto.
      wp_apply (wp_insert_cacheline_boundary with "[//]") as (boundary) "_" --no-auto. (* wp_apply uses wp_insert_cacheline_boundary for the cache-line boundary test on the record index *)
      wp_bind (if: #boundary then _ else _)%E. (* wp_bind isolates the conditional cache-line flush so the surrounding code can be handled afterward *)
      set (after_flush := (λ result : val,
        ⌜result = execute_val⌝ ∗ node_ptr ↦ addr ∗
        addr.[AtomicFast.Node.t, "Cnt"] ↦ updated.(Image.Node.Cnt') ∗
        addr.[AtomicFast.Node.t, "Records"] ↦ updated.(Image.Node.Records'))%I).
      iApply (wp_wand _ _ _ after_flush with "[Hnode Hcount Hrecords]"). (* iApply with wp_wand keeps the prepared node image available across the optional flush *)
      * destruct boundary.
        -- wp_auto.
           assert (Hlast : (Z.of_nat (S (length entries)) < sint.Z updated.(Image.Node.Records').(slice.len))%Z)
             by exact (proj2 (proj2 Hbounds)).
           rewrite Hnext_count decide_True; last lia.
           wp_pures.
           wp_apply (wp_insert_flush with "[//]") --no-auto. (* wp_apply uses wp_insert_flush for the modeled flush call on the selected record *)
           wp_pures. subst after_flush. by iFrame.
        -- wp_pures. subst after_flush. by iFrame.
      * iIntros (result) "(-> & Hnode & Hcount & Hrecords)".
        set (next := Image.Record.mk spare.(Image.Record.Key') null).
        assert (Hready : insert_ready old updated entries sentinel next unused').
        {
          unfold insert_ready.
          assert (Hbeforecount : sint.Z updated.(Image.Node.Cnt') = Z.of_nat (length entries))
            by exact (proj1 Hbounds).
          assert (Hnewslice : sint.Z updated.(Image.Node.Records').(slice.len) =
            Z.of_nat (length (entries ++ sentinel :: next :: unused')))
            by (rewrite Hrec_eq Hslice !length_app; reflexivity).
          assert (Hnewmarker : updated.(Image.Node.LeftmostPtr') ≠ null) by now rewrite Hleft_eq.
          repeat first [assumption | reflexivity | split]. lia.
        }
        set (new := node_state_with_valid_pair_values old (insert_spec old.(node_valid_pairs) key ptr)).
        assert (Hstep : insert_step addr key ptr old true new).
        {
          apply insert_step_success_iff. (* apply uses insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
          exact (conj Hwf (conj (eq_sym Haddr)
            (conj Hkeyfresh (conj Hptrnonnull (conj Hptrfresh (conj Hroom_nat eq_refl)))))).
        }
        assert (Hupdated_marker : updated.(Image.Node.LeftmostPtr') = marker) by now rewrite Hleft_eq.
        assert (Hupdated_fresh : ptr ≠ updated.(Image.Node.LeftmostPtr')) by now rewrite Hleft_eq.
        iAssert (owns_write_image addr (write_image updated (entries ++ sentinel :: next :: unused')))
          with "[Hrecords Hleft Hsibling Hcount Hcapacity Hdirection Hslots]" as "Himage".
        { rewrite /owns_write_image /owns_node_fields /=. iFrame. }
        do 3 wp_pure.
        iApply (wp_FASTInsert_loop_entry_publishes node_ptr key_ptr ptr_ptr addr old new updated (* iApply uses wp_FASTInsert_loop_entry_publishes to run the loop from its prepared entry and account for whether it publishes inside the loop *)
          entries sentinel next unused' key ptr Φ Hready Hstep Hupdated_fresh
          with "[$Hatomic $Hnode $key $ptr $Himage]").
        iIntros (inserted_param i_param) "Hexit".
        iApply (wp_FASTInsert_after_loop_state node_ptr key_ptr ptr_ptr inserted_param i_param addr γ marker (* iApply uses wp_FASTInsert_after_loop_state to run the post-loop code and return the caller's share of the new abstract state *)
          old new updated entries sentinel next unused' key ptr Hready Hstep Hupdated_fresh Hupdated_marker
          with "[$Hatomic $Hsync $Hmutex $Hlocked $Hstate $Hexit]").
        iNext. iIntros (image) "(Hcaller & %Hclean_exit)".
        iApply ("HΦ" $! true new image). iFrame. iPureIntro. by split.
  - wp_pure. wp_auto.
    assert (Hfull : insert_step addr key ptr old false old).
    {
      apply insert_step_full_iff. (* apply uses insert_step_full_iff for the full-node rule, which identifies the unchanged abstract state *)
      split; first exact Hwf. split; first exact (eq_sym Haddr).
      split; first exact Hkeyfresh. split; first exact Hptrnonnull.
      split; first exact Hptrfresh. split; [lia | reflexivity].
    }
    iAssert (owns_write_image addr (write_image header records))
      with "[Hrecords Hleft Hsibling Hcount Hcapacity Hdirection Hslots]" as "Himage".
    { rewrite /owns_write_image /owns_node_fields /= Hsibling. iFrame. }
    wp_apply (wp_insert_state_unlock addr γ marker old (write_image header records) (* wp_apply uses wp_insert_state_unlock to return a clean image and one state-token share to the mutex, keeping the other share for the caller *)
      Hentry Hheader_marker with "[$Hsync $Hmutex $Hlocked $Hstate $Himage]") as "Hcaller" --no-auto.
    wp_pures.
    iApply ("HΦ" $! false old (write_image header records)).
    iFrame. iPureIntro. exact (conj Hfull (conj Hentry Hheader_marker)).
Qed.

End InsertReturn.

From Perennial.algebra Require Import na_heap. (* use heap ownership and its connection to the concrete heap state *)
From iris.bi.lib Require Import fractional. (* use Iris rules for splitting and combining ownership shares *)

Definition insert_image_has_slice_length (image : node_image) : Prop := (* require the slice length in the header to match the number of records in the image *)
  sint.Z image.(image_node).(Image.Node.Records').(slice.len) =
    Z.of_nat (length image.(image_records)).

Local Lemma insert_image_old_or_new_length old new image other : (* {two images allowed for the same old and new states with equal capacities} compare record-list lengths {the images have equal record-list lengths} *)
  new.(node_capacity) = old.(node_capacity) ->
  insert_image_old_or_new old new image ->
  insert_image_old_or_new old new other ->
  length image.(image_records) = length other.(image_records).
Proof.
  intros Hcap [(_ & _ & _ & Hlen & _) | (_ & _ & _ & Hlen & _)]
    [(_ & _ & _ & Hother & _) | (_ & _ & _ & Hother & _)]; congruence. (* congruence uses equal capacities to equate the record-list lengths from either abstract endpoint *)
Qed.

Local Lemma apply_node_write_preserves_layout before write after : (* {a modeled node write that produces an after-image} apply_node_write {the slice descriptor and record-list length are unchanged} *)
  apply_node_write before write = Some after ->
  before.(image_node).(Image.Node.Records') = after.(image_node).(Image.Node.Records') /\
  length before.(image_records) = length after.(image_records).
Proof.
  destruct before as [header records], write;
    cbn [apply_node_write image_node image_records]; (* cbn reduces each modeled write to its operation on the original slice and record list *)
    try (destruct (records !! index); last discriminate);
    intros [= <-]; cbn [with_records image_node image_records add_direction add_count];
    split; try reflexivity; by rewrite length_insert.
Qed.

Section InsertPrefixHeap. (* define shared ownership of the image and the invariant used to observe reachable prefixes *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics}. (* fix the Go semantics used to interpret heap values and types *)
Collection PrefixHeapSemantics := sem. (* name the Go semantics dependency used by this section *)
Local Set Default Proof Using "PrefixHeapSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Definition prefix_records_share q slots (records : list Image.Record.t) : iProp Σ := (* describe a fractional share of each record's key and pointer words *)
  [∗ list] i ↦ record ∈ records,
    let slot := slice_index_ref AtomicFast.Record.t (Z.of_nat i) slots in
    slot.[AtomicFast.Record.t, "Key"] ↦{#q} record.(Image.Record.Key') ∗
    slot.[AtomicFast.Record.t, "Ptr"] ↦{#q} record.(Image.Record.Ptr').

Local Definition prefix_fields_share q addr (header : Image.Node.t) : iProp Σ := (* describe a fractional share of the tracked node header fields *)
  (addr.[AtomicFast.Node.t, "LeftmostPtr"] ↦{#q} header.(Image.Node.LeftmostPtr') ∗
   addr.[AtomicFast.Node.t, "SiblingPtr"] ↦{#q} header.(Image.Node.SiblingPtr') ∗
   addr.[AtomicFast.Node.t, "Cnt"] ↦{#q} header.(Image.Node.Cnt') ∗
   addr.[AtomicFast.Node.t, "NodeCapacity"] ↦{#q} header.(Image.Node.NodeCapacity') ∗
   addr.[AtomicFast.Node.t, "SearchDirFlag"] ↦{#q} header.(Image.Node.SearchDirFlag'))%I.

Local Definition prefix_image_share q addr (image : node_image) : iProp Σ := (* combine fractional shares of the node's slice field, header fields, and records *)
  let header := image.(image_node) in
  let slots := header.(Image.Node.Records') in
  (addr.[AtomicFast.Node.t, "Records"] ↦{#q} slots ∗ prefix_fields_share q addr header ∗
    prefix_records_share q slots image.(image_records))%I.

Local Instance prefix_typed_pointsto_fractional {V} `{!TypedPointsto (Σ := Σ) V} addr (v : V) : (* a share of a typed heap cell can be split and recombined *)
  Fractional (fun q => (addr ↦{#q} v)%I).
Proof. apply (fractional_of_dfractional (fun dq => typed_pointsto addr v dq)). Qed. (* apply uses fractional_of_dfractional for the fractional ownership rule for typed heap cells *)

Local Instance prefix_image_share_fractional addr image : (* ownership of the tracked node image can be split and recombined *)
  Fractional (fun q => prefix_image_share q addr image).
Proof.
  rewrite /prefix_image_share /prefix_fields_share /prefix_records_share. (* rewrite substitutes the established equality into the goal or hypotheses *)
  apply _. (* apply uses _ to discharge the current goal *)
Qed.

Local Instance prefix_image_share_as_fractional q addr image : (* register how the proof tactics can split or combine a node image share *)
  AsFractional (prefix_image_share q addr image) (fun q => prefix_image_share q addr image) q.
Proof. split; [reflexivity | apply _]. Qed. (* split supplies the fractional instance and the definitional equality required by AsFractional *)

Local Lemma prefix_image_full addr image : (* {a node address and image} prefix_image_share at fraction one {equals full ownership of that same image} *)
  prefix_image_share 1 addr image = owns_write_image addr image.
Proof. reflexivity. Qed. (* reflexivity checks that a share of one computes to full write-image ownership *)

Local Abbreviation owns_prefix_image := (prefix_image_share (1/2)). (* use a shorter name for the writer or invariant half of a node image *)
Local Abbreviation owns_prefix_records := (prefix_records_share (1/2)). (* use a shorter name for half ownership of the records *)
Local Abbreviation owns_prefix_fields := (prefix_fields_share (1/2)). (* use a shorter name for half ownership of the tracked header fields *)

Local Lemma prefix_image_half_split addr image : (* {an owned node image or two compatible half-shares of it} split or combine image ownership {full ownership is equivalent to the two half-shares} *)
  owns_write_image addr image ⊣⊢ owns_prefix_image addr image ∗ owns_prefix_image addr image.
Proof.
  pose proof (@fractional _ (fun q => prefix_image_share q addr image) _
    (1/2)%Qp (1/2)%Qp) as Hsplit.
  by rewrite Qp.half_half prefix_image_full in Hsplit. (* rewrite turns the fractional splitting law into two half-shares of the full image *)
Qed.

(** the mutex has its own proof and is outside the projected data *)
Local Definition prefix_image_without_lock (image : node_image) : node_image := (* set the lock field to its zero value for comparisons that ignore the lock *)
  let header := image.(image_node) in
  write_image (Image.Node.mk header.(Image.Node.LeftmostPtr') (zero_val GoSync.Mutex.t)
    header.(Image.Node.SiblingPtr') header.(Image.Node.Records') header.(Image.Node.Cnt')
    header.(Image.Node.NodeCapacity') header.(Image.Node.SearchDirFlag')) image.(image_records).

Local Lemma prefix_share_without_lock q addr image : (* {a fractional share of an image} zero the lock field in the image description {the tracked ownership assertion is unchanged} *)
  prefix_image_share q addr (prefix_image_without_lock image) = prefix_image_share q addr image.
Proof. reflexivity. Qed. (* reflexivity checks that resetting the untracked lock field changes none of the owned resources *)

Local Lemma prefix_records_share_agree slots records other : (* {two equal-length half-shares tied to the same record slice} record-share agreement {the record lists are equal} *)
  length records = length other ->
  owns_prefix_records slots records -∗ owns_prefix_records slots other -∗ ⌜records = other⌝.
Proof.
  intros Hlength. iIntros "Hrecords Hother".
  iAssert (∀ i, ⌜records !! i = other !! i⌝)%I with "[Hrecords Hother]" as "%Hlookup".
  {
    iIntros (i).
    destruct (records !! i) as [[key ptr]|] eqn:Hr. (* destruct selects the existing record so the two shares can be compared field by field *)
    - destruct (other !! i) as [[other_key other_ptr]|] eqn:Ho. (* destruct separates the record returned by lookup from the missing-index case *)
      + iDestruct (big_sepL_lookup _ _ _ _ Hr with "Hrecords") as "[Hkey Hptr]".
        iDestruct (big_sepL_lookup _ _ _ _ Ho with "Hother") as "[Hotherkey Hotherptr]".
        iEval (cbn [Image.Record.Key' Image.Record.Ptr']) in "Hkey Hotherkey Hptr Hotherptr".
        iCombine "Hkey Hotherkey" gives %->. iCombine "Hptr Hotherptr" gives %->. done.
      + apply lookup_lt_Some in Hr. apply lookup_ge_None in Ho. iPureIntro. lia.
    - destruct (other !! i) eqn:Ho; last done.
      apply lookup_ge_None in Hr. apply lookup_lt_Some in Ho. iPureIntro. lia.
  }
  iPureIntro. by apply list_eq.
Qed.

Local Lemma prefix_image_share_agree addr image other : (* {two equal-length half-shares tied to the same node} image-share agreement {the tracked header fields and record lists agree apart from the lock field} *)
  length image.(image_records) = length other.(image_records) ->
  owns_prefix_image addr image -∗ owns_prefix_image addr other -∗
  ⌜prefix_image_without_lock image = prefix_image_without_lock other⌝.
Proof.
  intros Hlength. iIntros "Himage Hother".
  destruct image as [[left lock sibling slots count capacity direction] records],
    other as [[left' lock' sibling' slots' count' capacity' direction'] other].
  iEval (rewrite /prefix_image_share /prefix_fields_share /=) in "Himage Hother".
  iDestruct "Himage" as "(Hslots & (Hl & Hs & Hc & Hcap & Hd) & Hr)".
  iDestruct "Hother" as "(Hslots' & (Hl' & Hs' & Hc' & Hcap' & Hd') & Hr')".
  iCombine "Hslots Hslots'" gives %->.
  iCombine "Hl Hl'" gives %->. iCombine "Hs Hs'" gives %->.
  iCombine "Hc Hc'" gives %->. iCombine "Hcap Hcap'" gives %->. iCombine "Hd Hd'" gives %->.
  iDestruct (prefix_records_share_agree with "Hr Hr'") as %->; first exact Hlength. (* iDestruct turns agreement of the record shares into equality of the two record lists *)
  done.
Qed.

Definition insert_prefix_inv_body addr old new : iProp Σ := (* the invariant owns half of a correctly sized image that represents either abstract endpoint *)
  (∃ image, owns_prefix_image addr image ∗
    ⌜insert_image_has_slice_length image ∧ insert_image_old_or_new old new image⌝)%I.

Definition insert_prefix_inv (N : namespace) addr old new : iProp Σ := (* keep the old-or-new image property in an Iris invariant for this insert call *)
  inv N (insert_prefix_inv_body addr old new).

Lemma init_insert_prefix_inv N addr old new image : (* {full ownership of a correctly sized old-or-new image} initialize the prefix invariant {the invariant and writer each receive a half-share} *)
  insert_image_has_slice_length image ->
  insert_image_old_or_new old new image ->
  owns_write_image addr image ={⊤}=∗ insert_prefix_inv N addr old new ∗ owns_prefix_image addr image.
Proof.
  intros Hlength Hsafe. iIntros "Himage".
  iEval (rewrite prefix_image_half_split) in "Himage".
  iDestruct "Himage" as "[Hcaller Hsnapshot]".
  iMod (inv_alloc N _ (insert_prefix_inv_body addr old new) with "[Hsnapshot]") as "#Hinv". (* iMod installs the Iris invariant with the image and resources it protects *)
  { iNext. iExists image. iFrame. done. } (* iExists supplies the concrete state or image that witnesses the postcondition *)
  iModIntro. iFrame. iExact "Hinv".
Qed.

Local Lemma insert_prefix_image_access N addr old new before : (* {the prefix invariant and the writer's allowed before-image share, with equal abstract capacities} prefix image access {full ownership is available for a modeled write whose allowed after-image restores the invariant and returns a half-share} *)
  new.(node_capacity) = old.(node_capacity) ->
  insert_image_old_or_new old new before ->
  insert_prefix_inv N addr old new -∗ owns_prefix_image addr before
    ={⊤,⊤∖↑N}=∗ owns_write_image addr before ∗
      (∀ write after, ⌜apply_node_write before write = Some after⌝ -∗
        ⌜insert_image_old_or_new old new after⌝ -∗ owns_write_image addr after
          ={⊤∖↑N,⊤}=∗ owns_prefix_image addr after).
Proof.
  intros Hcap Hbefore. iIntros "#Hinv Hbefore".
  iInv N as ">(%current & Hsnapshot & %Hcurrent)" "Hclose". (* iInv opens the prefix invariant to obtain the current image share and its old-or-new property *)
  destruct Hcurrent as [Hlength Hcurrent].
  iDestruct (prefix_image_share_agree with "Hbefore Hsnapshot") as %Hagree. (* iDestruct uses prefix_image_share_agree for agreement of the two image shares, ignoring the lock field *)
  { by eapply insert_image_old_or_new_length. } (* eapply uses insert_image_old_or_new_length, which shows that any two allowed images have the same record count in the slice when the abstract capacity stays fixed *)
  iEval (rewrite -(prefix_share_without_lock _ _ current) -Hagree prefix_share_without_lock) in "Hsnapshot".
  iModIntro. iSplitL "Hbefore Hsnapshot".
  { rewrite prefix_image_half_split. iFrame. } (* rewrite exchanges full heap ownership for the two compatible image shares *)
  iIntros (write after Hupdate Hsafe) "Hafter".
  destruct (apply_node_write_preserves_layout _ _ _ Hupdate) as [Hslots Hrecords]. (* destruct uses apply_node_write_preserves_layout, which shows that a modeled atomic write preserves the slice and the length of its record list *)
  assert (Hafter : insert_image_has_slice_length after).
  {
    change (insert_image_has_slice_length (prefix_image_without_lock current)) in Hlength.
    rewrite -Hagree in Hlength.
    change (insert_image_has_slice_length before) in Hlength.
    unfold insert_image_has_slice_length in *. by rewrite -Hslots -Hrecords.
  }
  iEval (rewrite prefix_image_half_split) in "Hafter".
  iDestruct "Hafter" as "[Hcaller Hsnapshot]".
  iMod ("Hclose" with "[Hsnapshot]") as "_". (* iMod restores the invariant through its closing continuation *)
  { iNext. iExists after. iFrame. done. }
  by iFrame.
Qed.

End InsertPrefixHeap.

Local Abbreviation owns_prefix_image := (prefix_image_share (1/2)). (* use a shorter name for half ownership of a node image in the heap projection proof *)
Local Abbreviation owns_prefix_records := (prefix_records_share (1/2)). (* use a shorter name for half ownership of the records in the heap projection proof *)
Local Abbreviation owns_prefix_fields := (prefix_fields_share (1/2)). (* use a shorter name for half ownership of the tracked header fields in the heap projection proof *)

Section InsertHeapProjection. (* define how to read a node image directly from a concrete execution heap *)
Context {ext : ffi_syntax} {ffi : ffi_model}. (* fix the external call syntax and state model for the concrete heap *)
Context {go_lctx : @GoLocalContext ext} {go_gctx : @GoGlobalContext ext}. (* fix the local and global Go contexts used to locate struct fields *)
Context {sem : go.Semantics}. (* fix the Go semantics used to interpret heap values and types *)

Local Definition prefix_heap_word_at (state : @lang.state ext ffi) addr value : Prop := (* check that a concrete heap address contains the specified word *)
  option_map snd (state.(lang.heap) !! addr) = Some value.

Definition FASTInsert_image_at addr (state : @lang.state ext ffi) (image : node_image) : Prop := (* require the concrete heap to contain the header fields and record words described by the image *)
  let header := image.(image_node) in
  let slots := header.(Image.Node.Records') in
  prefix_heap_word_at state addr.[AtomicFast.Node.t, "LeftmostPtr"] (#header.(Image.Node.LeftmostPtr'))%V /\
  prefix_heap_word_at state addr.[AtomicFast.Node.t, "SiblingPtr"] (#header.(Image.Node.SiblingPtr'))%V /\
  prefix_heap_word_at state addr.[AtomicFast.Node.t, "Records"] (#slots)%V /\
  prefix_heap_word_at state addr.[AtomicFast.Node.t, "Cnt"] (#header.(Image.Node.Cnt'))%V /\
  prefix_heap_word_at state addr.[AtomicFast.Node.t, "NodeCapacity"] (#header.(Image.Node.NodeCapacity'))%V /\
  prefix_heap_word_at state addr.[AtomicFast.Node.t, "SearchDirFlag"] (#header.(Image.Node.SearchDirFlag'))%V /\
  insert_image_has_slice_length image /\
  (forall i record, image.(image_records) !! i = Some record ->
    let slot := slice_index_ref AtomicFast.Record.t (Z.of_nat i) slots in
    prefix_heap_word_at state slot.[AtomicFast.Record.t, "Key"] (#record.(Image.Record.Key'))%V /\
    prefix_heap_word_at state slot.[AtomicFast.Record.t, "Ptr"] (#record.(Image.Record.Ptr'))%V).

Definition FASTInsert_state_is_good addr old new (state : @lang.state ext ffi) : Prop := (* a concrete state is good when its heap contains an image of an allowed abstract endpoint *)
  exists image, FASTInsert_image_at addr state image /\ insert_image_old_or_new old new image.

End InsertHeapProjection.

Section InsertPrefixObserver. (* use Iris heap ownership to establish facts about the concrete execution state *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics}. (* fix the Go semantics used to interpret heap values and types *)
Collection ObserverSemantics := sem. (* name the Go semantics dependency used by this section *)
Local Set Default Proof Using "ObserverSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Lemma prefix_heap_word_owned state addr q value : (* {the concrete heap interpretation and ownership of a word at an address} concrete heap lookup {the value at that address is the owned word} *)
  na_heap_ctx tls state.(lang.heap) -∗ heap_pointsto addr q value -∗
  ⌜prefix_heap_word_at state addr value⌝.
Proof.
  iIntros "Hheap Hword".
  iDestruct (heap_pointsto_na_acc with "Hword") as "[Hword _]".
  iDestruct (na_heap_read with "Hheap Hword") as (mode readers) "%Hlookup".
  iPureIntro. destruct Hlookup as [Hlookup _]. by rewrite /prefix_heap_word_at Hlookup. (* iPureIntro and rewrite transfer the owned word’s lookup equality to the concrete heap predicate *)
Qed.

Local Lemma prefix_image_projects addr state image nt : (* {the concrete state interpretation and a correctly sized owned image share} project the node image {the concrete heap contains the header fields and records described by the image} *)
  insert_image_has_slice_length image ->
  state_interp state nt -∗ owns_prefix_image addr image -∗
  ⌜FASTInsert_image_at addr state image⌝.
Proof.
  intros Hlength. iIntros "(Hheap & _) Himage".
  iEval (rewrite /prefix_image_share /prefix_fields_share /=) in "Himage".
  iDestruct "Himage" as "(Hr & (Hl & Hs & Hc & Hcap & Hd) & Hrecords)".
  iEval (rewrite !typed_pointsto_unseal_eq /=) in "Hr Hl Hs Hc Hcap Hd".
  iDestruct "Hr" as "[Hr _]". iDestruct "Hl" as "[Hl _]". iDestruct "Hs" as "[Hs _]".
  iDestruct "Hc" as "[Hc _]". iDestruct "Hcap" as "[Hcap _]". iDestruct "Hd" as "[Hd _]".
  iDestruct (prefix_heap_word_owned with "Hheap Hl") as %?. (* iDestruct uses prefix_heap_word_owned for the link between ownership of the word and its value in the concrete heap *)
  iDestruct (prefix_heap_word_owned with "Hheap Hs") as %?.
  iDestruct (prefix_heap_word_owned with "Hheap Hr") as %?.
  iDestruct (prefix_heap_word_owned with "Hheap Hc") as %?.
  iDestruct (prefix_heap_word_owned with "Hheap Hcap") as %?.
  iDestruct (prefix_heap_word_owned with "Hheap Hd") as %?.
  rewrite /FASTInsert_image_at. do 7 (iSplit; first done).
  iIntros (i record Hrecord).
  iDestruct (big_sepL_lookup _ _ _ _ Hrecord with "Hrecords") as "[Hkey Hptr]".
  iEval (rewrite !typed_pointsto_unseal_eq /=) in "Hkey Hptr".
  iDestruct "Hkey" as "[Hkey _]". iDestruct "Hptr" as "[Hptr _]".
  iDestruct (prefix_heap_word_owned with "Hheap Hkey") as %?.
  iDestruct (prefix_heap_word_owned with "Hheap Hptr") as %?.
  done.
Qed.

Lemma insert_prefix_inv_observe N addr old new state nt : (* {the prefix invariant and the concrete state interpretation} observe the prefix image {the concrete heap contains an image of the old or new state} *)
  insert_prefix_inv N addr old new -∗ state_interp state nt
    ={⊤,∅}=∗ ⌜FASTInsert_state_is_good addr old new state⌝.
Proof.
  iIntros "#Hinv Hstate".
  iInv N as ">(%image & Himage & %Hfacts)" "_". (* iInv opens the prefix invariant to obtain the current image share and its old-or-new property *)
  destruct Hfacts as [Hlength Hsafe].
  iDestruct (prefix_image_projects with "Hstate Himage") as %Hat; first exact Hlength. (* iDestruct uses prefix_image_projects for the projection from Iris ownership of the image to the concrete state *)
  iApply fupd_mask_intro_discard; first set_solver.
  iPureIntro. by exists image.
Qed.

End InsertPrefixObserver.

Section InsertPrefixStores. (* prove that generated insert stores and loop fragments preserve the prefix invariant *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} {atomic_sem : atomic.Assumptions}. (* assume the Go and generated FAST semantics, with atomic operations used by this section *)
Collection PrefixStoreSemantics := sem + fast_sem + atomic_sem. (* group the Go, FAST and atomic operation assumptions for this section *)
Local Set Default Proof Using "PrefixStoreSemantics". (* use the named assumptions as the default for proofs in this section *)

(** the shared image invariant opens at the atomic reduction and closes with the exact updated image
    before the Go wrapper continues *)
Local Lemma wp_atomic_prefix_write N addr old new before write after : (* {the prefix invariant, an allowed writer share, and a modeled write to an allowed after-image} atomic_node_write under the invariant {returns the modeled result and restores the invariant and writer share with the after-image} *)
  new.(node_capacity) = old.(node_capacity) ->
  apply_node_write before write = Some after ->
  insert_image_old_or_new old new before ->
  insert_image_old_or_new old new after ->
  {{{ is_pkg_init atomic ∗ insert_prefix_inv N addr old new ∗ owns_prefix_image addr before }}}
    atomic_node_write addr before.(image_node).(Image.Node.Records') write
  {{{ RET atomic_node_write_result before write; owns_prefix_image addr after }}}.
Proof.
  intros Hcap Hwrite Hbefore Hafter.
  iIntros (Φ) "(#Hinit & #Hinv & Himage) HΦ".
  destruct before as [header records].
  destruct write as [index key | index ptr | delta | delta]; (* destruct handles the distinct atomic write operations separately *)
    cbn [apply_node_write atomic_node_write atomic_node_write_result image_node image_records] in Hwrite |- *.
  - destruct (records !! index) as [record|] eqn:Hrecord; last discriminate.
    injection Hwrite as <-.
    wp_apply wp_StoreUint64. (* wp_apply uses wp_StoreUint64 for the atomic key store, returning ownership with the replacement value *)
    iMod (insert_prefix_image_access N addr old new _ Hcap Hbefore with "Hinv Himage") as "[Himage Hclose]". (* iMod obtains full ownership for this atomic write, with a closing rule that restores the image share *)
    iDestruct "Himage" as "(Hdescriptor & Hfields & Hslots)".
    iEval (unfold owns_records) in "Hslots".
    iDestruct (big_sepL_insert_acc _ _ _ _ Hrecord with "Hslots") as "([Hkey Hptr] & Hput)". (* iDestruct uses big_sepL_insert_acc for access to the target record and a way to rebuild ownership after replacing it *)
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>". (* iApply uses fupd_mask_intro for the mask change required by the atomic rule, with a token to restore the mask *)
    iExists record.(Image.Record.Key'). iFrame "Hkey".
    iIntros "Hkey". iMod "Hmask" as "_".
    iMod ("Hclose" $! (WriteRecordKey index key) _ with "[] [] [Hdescriptor Hfields Hput Hkey Hptr]") as "Himage". (* iMod closes the invariant with the modeled after-image from this atomic write *)
    { iPureIntro. cbn [apply_node_write image_records image_node]. by rewrite Hrecord. }
    { done. }
    { rewrite /owns_write_image /with_records /=. iFrame "Hdescriptor Hfields".
      iApply ("Hput" $! (Image.Record.mk key record.(Image.Record.Ptr')) with "[$Hkey $Hptr]"). }
    iModIntro. iApply "HΦ". iExact "Himage".
  - destruct (records !! index) as [record|] eqn:Hrecord; last discriminate.
    injection Hwrite as <-.
    wp_apply wp_StorePointer. (* wp_apply uses wp_StorePointer for the atomic pointer store, returning ownership with the replacement pointer *)
    iMod (insert_prefix_image_access N addr old new _ Hcap Hbefore with "Hinv Himage") as "[Himage Hclose]".
    iDestruct "Himage" as "(Hdescriptor & Hfields & Hslots)".
    iEval (unfold owns_records) in "Hslots".
    iDestruct (big_sepL_insert_acc _ _ _ _ Hrecord with "Hslots") as "([Hkey Hptr] & Hput)".
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>".
    iExists record.(Image.Record.Ptr'). iFrame "Hptr".
    iIntros "Hptr". iMod "Hmask" as "_".
    iMod ("Hclose" $! (WriteRecordPointer index ptr) _ with "[] [] [Hdescriptor Hfields Hput Hkey Hptr]") as "Himage". (* iMod closes the invariant with the modeled after-image from this atomic write *)
    { iPureIntro. cbn [apply_node_write image_records image_node]. by rewrite Hrecord. }
    { done. }
    { rewrite /owns_write_image /with_records /=. iFrame "Hdescriptor Hfields".
      iApply ("Hput" $! (Image.Record.mk record.(Image.Record.Key') ptr) with "[$Hkey $Hptr]"). }
    iModIntro. iApply "HΦ". iExact "Himage".
  - injection Hwrite as <-.
    wp_apply wp_AddUint64. (* wp_apply uses wp_AddUint64 for the atomic unsigned addition, exposing the updated value and cell ownership *)
    iMod (insert_prefix_image_access N addr old new _ Hcap Hbefore with "Hinv Himage") as "[Himage Hclose]".
    iDestruct "Himage" as "(Hdescriptor & (Hleft & Hsibling & Hcount & Hcapacity & Hdirection) & Hslots)".
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>".
    iExists header.(Image.Node.SearchDirFlag'). iFrame "Hdirection".
    iIntros "Hdirection". iMod "Hmask" as "_".
    iMod ("Hclose" $! (AddDirection delta) _ with "[] [] [Hdescriptor Hleft Hsibling Hcount Hcapacity Hdirection Hslots]") as "Himage". (* iMod closes the invariant with the modeled after-image from this atomic write *)
    { done. }
    { done. }
    { rewrite /owns_write_image /owns_node_fields /add_direction /=. iFrame. }
    iModIntro. iApply "HΦ". iExact "Himage".
  - injection Hwrite as <-.
    wp_apply wp_AddInt64. (* wp_apply uses wp_AddInt64 for the atomic signed addition, exposing the updated value and cell ownership *)
    iMod (insert_prefix_image_access N addr old new _ Hcap Hbefore with "Hinv Himage") as "[Himage Hclose]".
    iDestruct "Himage" as "(Hdescriptor & (Hleft & Hsibling & Hcount & Hcapacity & Hdirection) & Hslots)".
    iApply fupd_mask_intro; first set_solver. iIntros "Hmask !>".
    iExists header.(Image.Node.Cnt'). iFrame "Hcount".
    iIntros "Hcount". iMod "Hmask" as "_".
    iMod ("Hclose" $! (AddCount delta) _ with "[] [] [Hdescriptor Hleft Hsibling Hcount Hcapacity Hdirection Hslots]") as "Himage". (* iMod closes the invariant with the modeled after-image from this atomic write *)
    { done. }
    { done. }
    { rewrite /owns_write_image /owns_node_fields /add_count /=. iFrame. }
    iModIntro. iApply "HΦ". iExact "Himage".
Qed.

Lemma wp_FASTInsert_prefix_operands site node_param index_param key_param ptr_param (* {valid store operands, matching modeled event, and the writer's image share} generated prefix-store operand evaluation {reaches the resolved atomic call with the locals and the image share available} *)
    addr index i key ptr image write (Φ : val -> iProp Σ) :
  insert_store_bounds site image index i ->
  insert_store_event site image index key ptr = Some write ->
  let locals := insert_store_locals site node_param index_param key_param ptr_param addr i key ptr in
  locals ∗ owns_prefix_image addr image -∗
  (locals ∗ owns_prefix_image addr image -∗
    WP atomic_node_write addr image.(image_node).(Image.Node.Records') write {{ Φ }}) -∗
  WP insert_store_with_locals site node_param index_param key_param ptr_param {{ Φ }}.
Proof.
  intros Hbounds Hevent locals.
  assert (Hzero : sint.Z (W64 0) = Z.of_nat 0) by reflexivity.
  iIntros "(Hlocals & Himage) Hwrite".
  destruct site; (* destruct specializes the operands and safety conditions to each generated store site *)
    cbn [insert_store_bounds insert_store_event] in Hbounds, Hevent;
    rewrite /insert_store_with_locals /insert_store_expr /insert_masked_key_store /=;
    iDestruct "Hlocals" as "(Hnode & Hlocals)";
    iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  - injection Hevent as <-. wp_auto. (* injection derives equality of the arguments to the matching constructors *)
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /prefix_image_share /=.
    by iFrame.
  - destruct Hbounds as (Hindex & Hnext & Hlen).
    destruct (image.(image_records) !! index) as [record|] eqn:Hlookup; last discriminate. (* destruct separates the record returned by lookup from the missing-index case *)
    injection Hevent as <-.
    iEval (unfold prefix_records_share) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([HsourceKey HsourcePtr] & Hput)". (* iDestruct uses big_sepL_lookup_acc for access to one record in the separating conjunction, with a way to rebuild it *)
    iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
    wp_auto.
    rewrite Hnext decide_True; last lia. (* rewrite discharges the generated index or branch check using the established condition *)
    wp_auto.
    rewrite Hindex decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[$HsourceKey $HsourcePtr]") as "Hslots".
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /prefix_image_share /prefix_fields_share /=.
    by iFrame.
  - destruct Hbounds as (Hindex & Hnext & Hlen).
    destruct (image.(image_records) !! index) as [record|] eqn:Hlookup; last discriminate.
    injection Hevent as <-.
    iEval (unfold prefix_records_share) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([HsourceKey HsourcePtr] & Hput)".
    wp_auto.
    rewrite Hnext decide_True; last lia.
    wp_auto.
    rewrite Hindex decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[$HsourceKey $HsourcePtr]") as "Hslots".
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /prefix_image_share /=.
    by iFrame.
  - destruct Hbounds as (Hindex & Hnext & Hlen).
    destruct (image.(image_records) !! index) as [record|] eqn:Hlookup; last discriminate.
    injection Hevent as <-.
    iEval (unfold prefix_records_share) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([HsourceKey HsourcePtr] & Hput)".
    wp_auto.
    rewrite Hnext decide_True; last lia.
    wp_auto.
    rewrite Hindex decide_True; last lia.
    wp_auto.
    iDestruct ("Hput" with "[$HsourceKey $HsourcePtr]") as "Hslots".
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /prefix_image_share /=.
    by iFrame.
  - destruct Hbounds as (_ & Hnext & Hlen).
    injection Hevent as <-. iDestruct "Hlocals" as "(Hindex & Hkey)".
    wp_auto.
    rewrite Hnext decide_True; last lia.
    wp_auto.
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /prefix_image_share /=.
    by iFrame.
  - destruct Hbounds as (_ & Hnext & Hlen).
    injection Hevent as <-. iDestruct "Hlocals" as "(Hindex & Hptr)".
    wp_auto.
    rewrite Hnext decide_True; last lia.
    wp_auto.
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /prefix_image_share /=.
    by iFrame.
  - injection Hevent as <-.
    iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
    wp_auto.
    rewrite Hzero decide_True; last lia.
    wp_auto.
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /prefix_image_share /prefix_fields_share /=.
    by iFrame.
  - injection Hevent as <-. wp_auto.
    rewrite Hzero decide_True; last lia.
    wp_auto.
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /prefix_image_share /=.
    by iFrame.
  - injection Hevent as <-. wp_auto.
    rewrite Hzero decide_True; last lia.
    wp_auto.
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /prefix_image_share /=.
    by iFrame.
  - injection Hevent as <-. wp_auto.
    iApply "Hwrite". subst locals. rewrite /insert_store_locals /prefix_image_share /=.
    by iFrame.
Qed.

Local Lemma wp_FASTInsert_prefix_store N site node_param index_param key_param ptr_param addr (* {valid operands and a modeled store between allowed images under the prefix invariant} generated prefix store {returns the modeled result with the invariant restored and the writer's after-image share} *)
    index i key ptr old new before write after :
  new.(node_capacity) = old.(node_capacity) ->
  insert_store_bounds site before index i ->
  insert_store_event site before index key ptr = Some write ->
  apply_node_write before write = Some after ->
  insert_image_old_or_new old new before ->
  insert_image_old_or_new old new after ->
  let locals := insert_store_locals site node_param index_param key_param ptr_param addr i key ptr in
  {{{ is_pkg_init atomic ∗ insert_prefix_inv N addr old new ∗ locals ∗ owns_prefix_image addr before }}}
    insert_store_with_locals site node_param index_param key_param ptr_param
  {{{ RET atomic_node_write_result before write; locals ∗ owns_prefix_image addr after }}}.
Proof.
  intros Hcap Hbounds Hevent Hwrite Hbefore Hafter locals.
  iIntros (Φ) "(#Hinit & #Hinv & Hlocals & Himage) HΦ".
  iApply (wp_FASTInsert_prefix_operands _ _ _ _ _ _ _ _ _ _ _ _ _ Hbounds Hevent (* iApply uses wp_FASTInsert_prefix_operands to evaluate a generated store's operands while retaining the writer's half of the image *)
    with "[$Hlocals $Himage]").
  iIntros "[Hlocals Himage]".
  wp_apply (wp_atomic_prefix_write N _ _ _ _ _ _ Hcap Hwrite Hbefore Hafter (* wp_apply uses wp_atomic_prefix_write to open the invariant for one atomic write and restore it with the resulting allowed image *)
    with "[$Hinit $Hinv $Himage]").
  iIntros "Himage". iApply "HΦ". iFrame.
Qed.

Local Lemma wp_prefix_add_direction N node_param addr old new header records : (* {the prefix invariant and a writer share representing the old state} generated direction update {returns the incremented flag and an updated share representing the same old contents} *)
  new.(node_capacity) = old.(node_capacity) ->
  recoverable_node_image old header records ->
  {{{ is_pkg_init atomic ∗ insert_prefix_inv N addr old new ∗ node_param ↦ addr ∗
      owns_prefix_image addr (write_image header records) }}}
    insert_store_with_locals InsertDirection node_param null null null
  {{{ RET #(word.add header.(Image.Node.SearchDirFlag') (W64 1));
      node_param ↦ addr ∗ owns_prefix_image addr (write_image (add_direction header (W64 1)) records) }}}.
Proof.
  intros Hcap Hrecover.
  pose proof (recoverable_node_image_add_direction _ _ _ (W64 1) Hrecover) as Hnext. (* pose proof uses recoverable_node_image_add_direction for recoverability after changing just the direction field *)
  iIntros (Φ) "(#Hatomic & #Hinv & Hnode & Himage) HΦ".
  iApply (wp_FASTInsert_prefix_store N InsertDirection node_param null null null addr 0 (W64 0) (W64 0) null (* iApply uses wp_FASTInsert_prefix_store for the generated store wrapper and the old-or-new invariant at the atomic step *)
    old new (write_image header records) (AddDirection (W64 1)) _ Hcap I eq_refl eq_refl
    (or_introl Hrecover) (or_introl Hnext) with "[$Hatomic $Hinv $Himage Hnode]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & _) & Himage)". iApply "HΦ". iFrame.
Qed.

Local Lemma wp_prefix_prepare_sentinel N node_param addr old new header entries sentinel spare unused : (* {the prefix invariant and a recoverable old layout with a spare slot after the sentinel} generated sentinel preparation {clears the next sentinel, preserves old contents, and returns the writer's image share} *)
  new.(node_capacity) = old.(node_capacity) ->
  sentinel.(Image.Record.Ptr') = null ->
  ~ In null (map Image.Record.Ptr' entries) ->
  NoDup (header.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' entries) ->
  recoverable_node_image old header (entries ++ sentinel :: spare :: unused) ->
  let before := write_image header (entries ++ sentinel :: spare :: unused) in
  let after := write_image header
    (entries ++ sentinel :: Image.Record.mk spare.(Image.Record.Key') null :: unused) in
  insert_store_bounds InsertSentinel before (length entries) (W64 0) ->
  {{{ is_pkg_init atomic ∗ insert_prefix_inv N addr old new ∗ node_param ↦ addr ∗ owns_prefix_image addr before }}}
    insert_store_with_locals InsertSentinel node_param null null null
  {{{ RET #(); node_param ↦ addr ∗ owns_prefix_image addr after ∗
      ⌜recoverable_node_image old header after.(image_records)⌝ }}}.
Proof.
  intros Hcap Hnil Hnonnull Hunique Hrecover before after Hbounds.
  assert (Hevent : insert_store_event InsertSentinel before (length entries) (W64 0) null =
    Some (WriteRecordPointer (length entries + 1) null)).
  { cbn [insert_store_event before write_image image_records].
    rewrite list_lookup_middle; last reflexivity. (* rewrite uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
    replace (length entries + 1)%nat with (S (length entries)) by lia.
    by rewrite /= Hnil. }
  assert (Hwrite : apply_node_write before (WriteRecordPointer (length entries + 1) null) = Some after). (* assert states the exact modeled change in the targeted slot or field *)
  { subst before after.
    rewrite (app_assoc entries [sentinel] (spare :: unused)).
    rewrite (app_assoc entries [sentinel] (Image.Record.mk spare.(Image.Record.Key') null :: unused)).
    replace (length entries + 1)%nat with (length (entries ++ [sentinel])) by now rewrite length_app.
    apply apply_node_write_pointer_at_split. } (* apply uses apply_node_write_pointer_at_split for the pointer update at the slot after the unchanged prefix *)
  pose proof (recoverable_node_image_prepare_sentinel _ _ _ _ _ _ Hnil Hnonnull Hunique Hrecover) as Hnext. (* pose proof uses recoverable_node_image_prepare_sentinel, which shows that clearing a spare slot after the current sentinel keeps the old contents recoverable *)
  iIntros (Φ) "(#Hatomic & #Hinv & Hnode & Himage) HΦ".
  iApply (wp_FASTInsert_prefix_store N InsertSentinel node_param null null null addr (length entries) (W64 0) (W64 0) null (* iApply uses wp_FASTInsert_prefix_store for the generated store wrapper and the old-or-new invariant at the atomic step *)
    old new before _ after Hcap Hbounds Hevent Hwrite (or_introl Hrecover) (or_introl Hnext)
    with "[$Hatomic $Hinv $Himage Hnode]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & _) & Himage)". iApply "HΦ". iFrame. done.
Qed.

Local Lemma wp_prefix_masked_key N site node_param index_param key_param ptr_param addr (* {the prefix invariant, a masked key, and valid store operands} generated masked-key store {returns the updated writer share with the old-or-new property maintained} *)
    index i key ptr old new header prefix suffix masked_ptr old_key written_key :
  new.(node_capacity) = old.(node_capacity) ->
  masked_ptr ≠ null ->
  last_pointer header.(Image.Node.LeftmostPtr') prefix = masked_ptr ->
  let before := masked_key_image header prefix suffix masked_ptr old_key in
  let after := masked_key_image header prefix suffix masked_ptr written_key in
  recoverable_node_image old header before.(image_records) ->
  insert_store_bounds site before index i ->
  insert_store_event site before index key ptr = Some (WriteRecordKey (length prefix) written_key) ->
  let locals := insert_store_locals site node_param index_param key_param ptr_param addr i key ptr in
  {{{ is_pkg_init atomic ∗ insert_prefix_inv N addr old new ∗ locals ∗ owns_prefix_image addr before }}}
    insert_store_with_locals site node_param index_param key_param ptr_param
  {{{ RET #(); locals ∗ owns_prefix_image addr after ∗
     ⌜recoverable_node_image old header after.(image_records)⌝ }}}.
Proof.
  intros Hcap Hptr Hprev before after Hrecover Hbounds Hevent locals.
  assert (Hwrite : apply_node_write before (WriteRecordKey (length prefix) written_key) = Some after) (* assert states the exact modeled change in the targeted slot or field *)
    by apply apply_node_write_key_at_split. (* apply uses apply_node_write_key_at_split for the key update at the slot after the unchanged prefix *)
  assert (Hnext : recoverable_node_image old header after.(image_records)).
  {
    destruct (masked_key_store_crash_images old old header prefix suffix masked_ptr
      old_key written_key Hptr Hprev (or_introl Hrecover) after (or_intror eq_refl)) as [H | H]; exact H.
  }
  iIntros (Φ) "(#Hatomic & #Hinv & Hlocals & Himage) HΦ".
  iApply (wp_FASTInsert_prefix_store N site node_param index_param key_param ptr_param addr index i key ptr (* iApply uses wp_FASTInsert_prefix_store for the generated store wrapper and the old-or-new invariant at the atomic step *)
    old new before _ after Hcap Hbounds Hevent Hwrite (or_introl Hrecover) (or_introl Hnext)
    with "[$Hatomic $Hinv $Hlocals $Himage]").
  iNext. iIntros "[Hlocals Himage]". iApply "HΦ". iFrame. done.
Qed.

Local Lemma wp_prefix_publish N site node_param index_param key_param ptr_param addr (* {an old masked image share and a valid publication write for the specified new pairs} generated publication store under the invariant {returns the new recoverable image share with the invariant restored} *)
    index i key ptr old new header prefix suffix sentinel unused :
  let left := header.(Image.Node.LeftmostPtr') in
  let masked := Image.Record.mk key (last_pointer left prefix) in
  let published := Image.Record.mk key ptr in
  recoverable_node_image old header (prefix ++ masked :: suffix ++ sentinel :: unused) ->
  state_wf new ->
  new.(node_capacity) = old.(node_capacity) ->
  new.(node_valid_pairs) = map record_pair (prefix ++ published :: suffix) ->
  sentinel.(Image.Record.Ptr') = null ->
  ptr ≠ null ->
  ~ In null (map Image.Record.Ptr' (prefix ++ suffix)) ->
  NoDup (left :: map Image.Record.Ptr' (prefix ++ suffix)) ->
  ptr ∉ (left :: map Image.Record.Ptr' (prefix ++ suffix)) ->
  let before := write_image header (prefix ++ masked :: suffix ++ sentinel :: unused) in
  let after := write_image header (prefix ++ published :: suffix ++ sentinel :: unused) in
  insert_store_bounds site before index i ->
  insert_store_event site before index key ptr = Some (WriteRecordPointer (length prefix) ptr) ->
  let locals := insert_store_locals site node_param index_param key_param ptr_param addr i key ptr in
  {{{ is_pkg_init atomic ∗ insert_prefix_inv N addr old new ∗ locals ∗ owns_prefix_image addr before }}}
    insert_store_with_locals site node_param index_param key_param ptr_param
  {{{ RET #(); locals ∗ owns_prefix_image addr after ∗
      ⌜recoverable_node_image new header after.(image_records)⌝ }}}.
Proof.
  intros left masked published Himage Hwf Hcap Hnew Hnil Hptr Hnonnull Hunique Hfresh before after Hbounds Hevent locals.
  pose proof (recoverable_node_image_publish old new header prefix suffix sentinel unused key ptr (* pose proof uses recoverable_node_image_publish for the change from the old decoded contents to the new pair after publication *)
    Himage Hwf Hcap Hnew Hnil Hptr Hnonnull Hunique Hfresh) as Hnext.
  assert (Hwrite : apply_node_write before (WriteRecordPointer (length prefix) ptr) = Some after) (* assert states the exact modeled change in the targeted slot or field *)
    by apply apply_node_write_pointer_at_split. (* apply uses apply_node_write_pointer_at_split for the pointer update at the slot after the unchanged prefix *)
  iIntros (Φ) "(#Hatomic & #Hinv & Hlocals & Himage) HΦ".
  iApply (wp_FASTInsert_prefix_store N site node_param index_param key_param ptr_param addr index i key ptr (* iApply uses wp_FASTInsert_prefix_store for the generated store wrapper and the old-or-new invariant at the atomic step *)
    old new before _ after Hcap Hbounds Hevent Hwrite (or_introl Himage) (or_intror Hnext)
    with "[$Hatomic $Hinv $Hlocals $Himage]").
  iNext. iIntros "[Hlocals Himage]". iApply "HΦ". iFrame. done.
Qed.

Local Lemma wp_prefix_finish_count N node_param addr old new header records : (* {the prefix invariant and a published image with a count one short} generated count update {returns the incremented count and a clean new image share} *)
  new.(node_capacity) = old.(node_capacity) ->
  insert_published new header records ->
  {{{ is_pkg_init atomic ∗ insert_prefix_inv N addr old new ∗ node_param ↦ addr ∗
      owns_prefix_image addr (write_image header records) }}}
    insert_store_with_locals InsertCount node_param null null null
  {{{ RET #(word.add header.(Image.Node.Cnt') (W64 1));
      node_param ↦ addr ∗ owns_prefix_image addr (write_image (add_count header (W64 1)) records) ∗
      ⌜clean_node_image new (add_count header (W64 1)) records⌝ }}}.
Proof.
  intros Hcap (Hrecover & Hcount & Hsentinel & _).
  pose proof (clean_node_image_finish_count _ _ _ Hrecover Hcount Hsentinel) as Hnext. (* pose proof uses clean_node_image_finish_count, which shows that updating the count to match the decoded pairs makes an image clean when its sentinel is in the right slot *)
  iIntros (Φ) "(#Hatomic & #Hinv & Hnode & Himage) HΦ".
  iApply (wp_FASTInsert_prefix_store N InsertCount node_param null null null addr 0 (W64 0) (W64 0) null (* iApply uses wp_FASTInsert_prefix_store for the generated store wrapper and the old-or-new invariant at the atomic step *)
    old new (write_image header records) (AddCount (W64 1)) _ Hcap I eq_refl eq_refl
    (or_intror Hrecover) (or_intror (proj1 Hnext)) with "[$Hatomic $Hinv $Himage Hnode]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & _) & Himage)". iApply "HΦ". iFrame. done.
Qed.

Local Lemma wp_prefix_shift_iteration N node_param i_param addr old new header original (* {a writer image share at the loop head with a larger source key} generated shift iteration under the prefix invariant {moves the source right and supplies the next recoverable loop layout} *)
    prefix source shifted sentinel next unused (key i : w64) :
  new.(node_capacity) = old.(node_capacity) ->
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ->
  (uint.Z key < uint.Z source.(Image.Record.Key'))%Z ->
  let before := write_image header (insert_loop_records (prefix ++ [source]) shifted sentinel next unused) in
  let after := write_image header (insert_loop_records prefix (source :: shifted) sentinel next unused) in
  {{{ is_pkg_init atomic ∗ insert_prefix_inv N addr old new ∗ node_param ↦ addr ∗ i_param ↦ i ∗ owns_prefix_image addr before }}}
    FASTInsert_shift_body node_param i_param
  {{{ RET execute_val; node_param ↦ addr ∗ i_param ↦ i ∗ owns_prefix_image addr after ∗
      ⌜insert_loop_head old header original prefix (source :: shifted) sentinel next unused key
        (word.sub i (W64 1))⌝ }}}.
Proof.
  intros Hcap Hready Hhead Hgreater before after.
  destruct Hhead as (Hsplit & Hgreater_suffix & Hindex & Hbefore).
  assert (Hhead : insert_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i)
    by exact (conj Hsplit (conj Hgreater_suffix (conj Hindex Hbefore))).
  destruct (insert_loop_ready_bounds _ _ _ _ _ _ _ _ _ _ Hready Hhead) as (Hub & Hnext & Hlen). (* destruct uses insert_loop_ready_bounds to derive the loop index and destination bounds from the prepared layout and loop invariant *)
  assert (Hi : sint.Z i = Z.of_nat (length prefix)).
  { rewrite length_app /= in Hindex. lia. }
  assert (Hplus : length (prefix ++ [source]) = S (length prefix)).
  { rewrite length_app /=. lia. }
  assert (Hsource : source.(Image.Record.Ptr') ≠ null).
  { exact (proj1 (insert_loop_active_pointer _ _ _ _ _ _ _ _ _ Hready Hsplit)). }
  assert (Hlookup : before.(image_records) !! length prefix = Some source).
  { subst before. cbn [write_image image_records]. unfold insert_loop_records.
    rewrite <- app_assoc. apply list_lookup_middle. reflexivity. } (* apply uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
  set (mid := masked_key_image header (prefix ++ [source]) (shifted ++ next :: unused)
    source.(Image.Record.Ptr') (hd sentinel shifted).(Image.Record.Key')).
  assert (Hmiddle : recoverable_node_image old header mid.(image_records)).
  { exact (insert_loop_masked_image _ _ _ _ _ _ _ _ _ _ _ Hready Hhead). }
  assert (Hmasked_write : apply_node_write before
    (WriteRecordPointer (length (prefix ++ [source])) source.(Image.Record.Ptr')) = Some mid).
  { subst before mid. unfold insert_loop_records, masked_key_image.
    destruct (hd sentinel shifted); apply apply_node_write_pointer_at_split. } (* apply uses apply_node_write_pointer_at_split for the pointer update at the slot after the unchanged prefix *)
  assert (Hbounds : insert_store_bounds InsertLoopCopyPointer before (length prefix) i).
  { cbn [insert_store_bounds before write_image image_node]. rewrite <- Hplus. auto. }
  assert (Hpointer_event : insert_store_event InsertLoopCopyPointer before (length prefix) key null =
    Some (WriteRecordPointer (length (prefix ++ [source])) source.(Image.Record.Ptr'))).
  { cbn [insert_store_event]. by rewrite Hlookup Hplus. }
  iIntros (Φ) "(#Hatomic & #Hinv & Hnode & Hindex & Himage) HΦ".
  rewrite /FASTInsert_shift_body /insert_shift_code /=.
  wp_bind (insert_store_with_locals InsertLoopCopyPointer node_param i_param null null). (* wp_bind isolates the loop store copying a pointer to the destination slot so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_prefix_store N InsertLoopCopyPointer node_param i_param null null addr (* iApply uses wp_FASTInsert_prefix_store for the generated store wrapper and the old-or-new invariant at the atomic step *)
    (length prefix) i key null old new before _ mid Hcap Hbounds Hpointer_event Hmasked_write
    (or_introl Hbefore) (or_introl Hmiddle) with "[$Hatomic $Hinv $Himage Hnode Hindex]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hindex) & Himage)".
  wp_pures.
  wp_apply (wp_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_insert_fence for the modeled fence step with no change to the owned image *)
  wp_pures.
  assert (Hkey_lookup : mid.(image_records) !! length prefix = Some source).
  { subst mid. cbn [masked_key_image write_image image_records].
    rewrite <- app_assoc. apply list_lookup_middle. reflexivity. } (* rewrite identifies the record at the index immediately after the prefix *)
  assert (Hkey_event : insert_store_event InsertLoopCopyKey mid (length prefix) key null =
    Some (WriteRecordKey (length (prefix ++ [source])) source.(Image.Record.Key'))).
  { cbn [insert_store_event]. by rewrite Hkey_lookup Hplus. }
  assert (Hkey_bounds : insert_store_bounds InsertLoopCopyKey mid (length prefix) i) by exact Hbounds.
  wp_bind (insert_store_with_locals InsertLoopCopyKey node_param i_param null null). (* wp_bind isolates the loop store copying the shifted key so the surrounding code can be handled afterward *)
  iApply (wp_prefix_masked_key N InsertLoopCopyKey node_param i_param null null addr (length prefix) i key null old new header (prefix ++ [source]) (shifted ++ next :: unused) (* iApply uses wp_prefix_masked_key for the masked-key store under the prefix invariant *)
    source.(Image.Record.Ptr') (hd sentinel shifted).(Image.Record.Key') source.(Image.Record.Key')
    Hcap Hsource (insert_loop_last_pointer _ _ _) Hmiddle Hkey_bounds Hkey_event
    with "[$Hatomic $Hinv $Himage Hnode Hindex]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hindex) & Himage & %Hkey_rec)".
  assert (Hafter_eq : after = masked_key_image header (prefix ++ [source]) (shifted ++ next :: unused)
      source.(Image.Record.Ptr') source.(Image.Record.Key')).
  { subst after. unfold insert_loop_records, masked_key_image.
    rewrite <- app_assoc. by destruct source. }
  assert (Hafter_rec : recoverable_node_image old header after.(image_records)).
  { rewrite Hafter_eq. exact Hkey_rec. }
  assert (Hnext_head :
    insert_loop_head old header original prefix (source :: shifted) sentinel next unused key
      (word.sub i (W64 1))).
  {
    unfold insert_loop_head.
    split; first by rewrite Hsplit -app_assoc.
    split; first by constructor.
    split; last exact Hafter_rec.
    pose proof Hbefore as (Hwf & _).
    pose proof Hwf as (_ & Hcapacity & Hused & _).
    pose proof Hready as (_ & _ & Hentry_count & _).
    word.
  }
  iEval (rewrite -Hafter_eq) in "Himage".
  wp_pures.
  wp_apply (wp_insert_fence with "[//]") --no-auto.
  iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  wp_auto.
  wp_apply (wp_insert_cacheline_boundary with "[//]") as (boundary) "_" --no-auto. (* wp_apply uses wp_insert_cacheline_boundary for the cache-line boundary test on the record index *)
  destruct boundary.
  - wp_auto.
    rewrite Hnext decide_True; last lia.
    wp_pures.
    wp_apply (wp_insert_flush with "[//]") --no-auto. (* wp_apply uses wp_insert_flush for the modeled flush call on the selected record *)
    wp_pures.
    iApply "HΦ". rewrite /prefix_image_share. iFrame. done.
  - wp_pures.
    iApply "HΦ". rewrite /prefix_image_share. iFrame. done.
Qed.

Local Definition insert_prefix_published node_param key_param ptr_param inserted_param (* record that the loop published the new image and the writer still holds its half-share *)
    (addr : loc) (key : w64) (ptr : loc) new header : iProp Σ :=
  (∃ records, node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗ inserted_param ↦ true ∗
    owns_prefix_image addr (write_image header records) ∗ ⌜insert_published new header records⌝)%I.

Local Lemma wp_prefix_found_body N node_param key_param ptr_param inserted_param i_param addr (* {the prefix invariant and writer share at a found position for a legal insert} generated found-position branch {publishes the new pair while preserving the prefix invariant and returns the published layout} *)
    old new header original prefix source shifted sentinel next unused (key i : w64) (ptr : loc) :
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ->
  (uint.Z source.(Image.Record.Key') <= uint.Z key)%Z ->
  insert_step addr key ptr old true new ->
  ptr ≠ header.(Image.Node.LeftmostPtr') ->
  let before := write_image header (insert_loop_records (prefix ++ [source]) shifted sentinel next unused) in
  {{{ is_pkg_init atomic ∗ insert_prefix_inv N addr old new ∗
      insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i ∗
      owns_prefix_image addr before }}}
    FASTInsert_found_body node_param key_param ptr_param inserted_param i_param
  {{{ RET break_val; insert_prefix_published node_param key_param ptr_param inserted_param addr key ptr new header }}}.
Proof.
  intros Hready Hhead Hsource_key Hstep Hmarker_fresh before.
  destruct (insert_loop_ready_bounds _ _ _ _ _ _ _ _ _ _ Hready Hhead) as (_ & Hnext & Hlen). (* destruct uses insert_loop_ready_bounds to derive the loop index and destination bounds from the prepared layout and loop invariant *)
  pose proof Hhead as (Hsplit & _ & Hindex & Hbefore).
  assert (Hi : sint.Z i = Z.of_nat (length prefix)).
  { rewrite length_app /= in Hindex. lia. }
  assert (Hplus : length (prefix ++ [source]) = S (length prefix)).
  { rewrite length_app /=. lia. }
  pose proof (insert_loop_publish_pairs _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hready Hhead Hsource_key Hstep) as Hnew. (* pose proof uses insert_loop_publish_pairs, which shows that if the loop has found the insertion position, placing the new record there gives the required abstract pairs *)
  pose proof (insert_step_preserves_state_wf _ _ _ _ _ _ Hstep) as Hwf_new.
  apply insert_step_success_iff in Hstep as (_ & _ & _ & Hptr & Hfresh & _ & Hnew_state). (* apply uses insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
  assert (Hcap : new.(node_capacity) = old.(node_capacity)) by (rewrite Hnew_state; reflexivity).
  pose proof (insert_ready_pairs _ _ _ _ _ _ Hready) as Hpairs. (* pose proof uses insert_ready_pairs, which shows that the prepared image's original records are exactly the old state's valid pairs *)
  pose proof Hready as (_ & _ & _ & _ & _ & Hnil & Hnonnull & Hunique & _).
  rewrite Hsplit in Hnonnull, Hunique.
  assert (Hptr_fresh : ptr ∉ (header.(Image.Node.LeftmostPtr') ::
    map Image.Record.Ptr' ((prefix ++ [source]) ++ shifted))).
  {
    intros [Hmarker | Hin]%elem_of_cons; first by apply Hmarker_fresh.
    apply Hfresh. rewrite Hpairs map_map Hsplit.
    by apply list_elem_of_In.
  }
  assert (Hsource : source.(Image.Record.Ptr') ≠ null).
  { exact (proj1 (insert_loop_active_pointer _ _ _ _ _ _ _ _ _ Hready Hsplit)). }
  assert (Hlookup : before.(image_records) !! length prefix = Some source).
  { subst before. cbn [write_image image_records]. unfold insert_loop_records.
    rewrite <- app_assoc. by apply list_lookup_middle. } (* apply uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
  set (masked := masked_key_image header (prefix ++ [source]) (shifted ++ next :: unused)
    source.(Image.Record.Ptr') (hd sentinel shifted).(Image.Record.Key')).
  assert (Hmasked : recoverable_node_image old header masked.(image_records)).
  { exact (insert_loop_masked_image _ _ _ _ _ _ _ _ _ _ _ Hready Hhead). }
  assert (Hmasked_write : apply_node_write before
    (WriteRecordPointer (length (prefix ++ [source])) source.(Image.Record.Ptr')) = Some masked).
  { subst before masked. unfold insert_loop_records, masked_key_image.
    destruct (hd sentinel shifted); apply apply_node_write_pointer_at_split. } (* apply uses apply_node_write_pointer_at_split for the pointer update at the slot after the unchanged prefix *)
  assert (Hbounds : insert_store_bounds InsertLoopCopyPointer before (length prefix) i).
  { cbn [insert_store_bounds before write_image image_node]. rewrite <- Hplus. auto. }
  assert (Hpointer_event : insert_store_event InsertLoopCopyPointer before (length prefix) key ptr =
    Some (WriteRecordPointer (length (prefix ++ [source])) source.(Image.Record.Ptr'))).
  { cbn [insert_store_event]. by rewrite Hlookup Hplus. }
  iIntros (Φ) "(#Hatomic & #Hinv & (Hnode & Hkey & Hptr & Hinserted & Hindex) & Himage) HΦ".
  rewrite /FASTInsert_found_body /subst_insert_loop /insert_found_code /=.
  wp_bind (insert_store_with_locals InsertLoopCopyPointer node_param i_param key_param ptr_param). (* wp_bind isolates the loop store copying a pointer to the destination slot so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_prefix_store N InsertLoopCopyPointer node_param i_param key_param ptr_param addr (* iApply uses wp_FASTInsert_prefix_store for the generated store wrapper and the old-or-new invariant at the atomic step *)
    (length prefix) i key ptr old new before _ masked Hcap Hbounds Hpointer_event Hmasked_write
    (or_introl Hbefore) (or_introl Hmasked) with "[$Hatomic $Hinv $Himage Hnode Hindex]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hindex) & Himage)".
  wp_pures.
  wp_apply (wp_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_insert_fence for the modeled fence step with no change to the owned image *)
  wp_pures.
  assert (Hkey_bounds : insert_store_bounds InsertLoopKey masked (length prefix) i) by exact Hbounds.
  assert (Hkey_event : insert_store_event InsertLoopKey masked (length prefix) key ptr =
    Some (WriteRecordKey (length (prefix ++ [source])) key)).
  { cbn [insert_store_event]. by rewrite Hplus. }
  wp_bind (insert_store_with_locals InsertLoopKey node_param i_param key_param ptr_param). (* wp_bind isolates the loop store writing the new key under the mask so the surrounding code can be handled afterward *)
  iApply (wp_prefix_masked_key N InsertLoopKey node_param i_param key_param ptr_param addr (length prefix) i key ptr old new header (prefix ++ [source]) (shifted ++ next :: unused) (* iApply uses wp_prefix_masked_key for the masked-key store under the prefix invariant *)
    source.(Image.Record.Ptr') (hd sentinel shifted).(Image.Record.Key') key
    Hcap Hsource (insert_loop_last_pointer _ _ _) Hmasked Hkey_bounds Hkey_event
    with "[$Hatomic $Hinv $Himage Hnode Hindex Hkey]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hindex & Hkey) & Himage & %Hkey_rec)".
  assert (Hsource_last : last_pointer header.(Image.Node.LeftmostPtr') (prefix ++ [source]) =
    source.(Image.Record.Ptr')) by apply insert_loop_last_pointer.
  assert (Hkey_old : recoverable_node_image old header
    ((prefix ++ [source]) ++ Image.Record.mk key
      (last_pointer header.(Image.Node.LeftmostPtr') (prefix ++ [source])) :: shifted ++ next :: unused)).
  {
    rewrite Hsource_last. exact Hkey_rec.
  }
  wp_pures.
  wp_apply (wp_insert_fence with "[//]") --no-auto.
  wp_pures.
  set (written := write_image header ((prefix ++ [source]) ++ Image.Record.mk key
    (last_pointer header.(Image.Node.LeftmostPtr') (prefix ++ [source])) :: shifted ++ next :: unused)).
  assert (Hpublish_bounds : insert_store_bounds InsertLoopPublish written (length prefix) i) by exact Hbounds.
  assert (Hpublish_event : insert_store_event InsertLoopPublish written (length prefix) key ptr =
    Some (WriteRecordPointer (length (prefix ++ [source])) ptr)).
  { cbn [insert_store_event]. by rewrite Hplus. }
  iEval (rewrite -Hsource_last) in "Himage".
  wp_bind (insert_store_with_locals InsertLoopPublish node_param i_param key_param ptr_param). (* wp_bind isolates the loop store publishing the new pointer so the surrounding code can be handled afterward *)
  iApply (wp_prefix_publish N InsertLoopPublish node_param i_param key_param ptr_param addr (length prefix) i key ptr old new header (prefix ++ [source]) shifted next unused (* iApply uses wp_prefix_publish for the pointer publication step under the prefix invariant *)
    Hkey_old Hwf_new Hcap Hnew Hnil Hptr Hnonnull Hunique Hptr_fresh Hpublish_bounds Hpublish_event
    with "[$Hatomic $Hinv $Himage Hnode Hindex Hptr]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hindex & Hptr) & Himage & %Hpublished)".
  pose proof (insert_published_from_layout _ _ _ _ _ _ _ _ _ _ _ Hready Hsplit Hnew Hpublished) as Hfinish. (* pose proof uses insert_published_from_layout to derive the published-image conditions from the updated record layout *)
  iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  wp_auto.
  rewrite Hnext decide_True; last lia.
  wp_pures.
  wp_apply (wp_insert_flush with "[//]") --no-auto. (* wp_apply uses wp_insert_flush for the modeled flush call on the selected record *)
  wp_auto.
  iApply "HΦ". unfold insert_prefix_published. iExists _.
  rewrite /prefix_image_share. iFrame. done.
Qed.

Local Lemma wp_prefix_front_body N node_param key_param ptr_param addr (* {the prefix invariant and a front-insert image share for a legal insert} generated front-insert branch {publishes the new first pair while preserving the prefix invariant} *)
    old new header original sentinel next unused (key i : w64) (ptr : loc) :
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original [] original sentinel next unused key i ->
  insert_step addr key ptr old true new ->
  ptr ≠ header.(Image.Node.LeftmostPtr') ->
  let before := write_image header (insert_loop_records [] original sentinel next unused) in
  let records := Image.Record.mk key ptr :: original ++ next :: unused in
  {{{ is_pkg_init atomic ∗ insert_prefix_inv N addr old new ∗ node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗
      owns_prefix_image addr before }}}
    FASTInsert_front_body node_param key_param ptr_param
  {{{ RET execute_val; node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗
      owns_prefix_image addr (write_image header records) ∗ ⌜insert_published new header records⌝ }}}.
Proof.
  intros Hready Hhead Hstep Hmarker_fresh before records.
  pose proof Hhead as (_ & _ & _ & Hbefore).
  pose proof (insert_front_pairs _ _ _ _ _ _ _ _ _ _ _ Hready Hhead Hstep) as Hnew. (* pose proof uses insert_front_pairs, which shows that if the loop reaches the front, the abstract insertion puts the new pair first *)
  pose proof (insert_step_preserves_state_wf _ _ _ _ _ _ Hstep) as Hwf_new.
  apply insert_step_success_iff in Hstep as (_ & _ & _ & Hptr & Hfresh & _ & Hnew_state). (* apply uses insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
  assert (Hcap : new.(node_capacity) = old.(node_capacity)) by (rewrite Hnew_state; reflexivity).
  pose proof (insert_ready_pairs _ _ _ _ _ _ Hready) as Hpairs. (* pose proof uses insert_ready_pairs, which shows that the prepared image's original records are exactly the old state's valid pairs *)
  pose proof Hready as (_ & _ & _ & _ & _ & Hnil & Hnonnull & Hunique & Hmarker & Hlen).
  assert (Hptr_fresh : ptr ∉ (header.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' original)).
  {
    intros [Heq | Hin]%elem_of_cons; first by apply Hmarker_fresh.
    apply Hfresh. rewrite Hpairs map_map. by apply list_elem_of_In.
  }
  set (masked := masked_key_image header [] (original ++ next :: unused)
    header.(Image.Node.LeftmostPtr') (hd sentinel original).(Image.Record.Key')).
  assert (Hmasked : recoverable_node_image old header masked.(image_records)).
  { exact (insert_front_masked_image _ _ _ _ _ _ Hready Hbefore). }
  assert (Hmasked_write : apply_node_write before
    (WriteRecordPointer 0 header.(Image.Node.LeftmostPtr')) = Some masked).
  { subst before masked. unfold insert_loop_records, masked_key_image.
    destruct (hd sentinel original); reflexivity. }
  assert (Hbounds : insert_store_bounds InsertFrontMask before 0 i).
  { cbn [insert_store_bounds before write_image image_node]. rewrite Hlen length_app /=. lia. }
  iIntros (Φ) "(#Hatomic & #Hinv & Hnode & Hkey & Hptr & Himage) HΦ".
  rewrite /FASTInsert_front_body /subst_insert_loop /insert_front_code /=.
  wp_bind (insert_store_with_locals InsertFrontMask node_param null key_param ptr_param). (* wp_bind isolates the store masking the front slot with the leftmost pointer so the surrounding code can be handled afterward *)
  iApply (wp_FASTInsert_prefix_store N InsertFrontMask node_param null key_param ptr_param addr (* iApply uses wp_FASTInsert_prefix_store for the generated store wrapper and the old-or-new invariant at the atomic step *)
    0 i key ptr old new before _ masked Hcap Hbounds eq_refl Hmasked_write
    (or_introl Hbefore) (or_introl Hmasked) with "[$Hatomic $Hinv $Himage Hnode]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & _) & Himage)".
  wp_pures.
  wp_apply (wp_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_insert_fence for the modeled fence step with no change to the owned image *)
  wp_pures.
  wp_bind (insert_store_with_locals InsertFrontKey node_param null key_param ptr_param). (* wp_bind isolates the store writing the new key in the front slot so the surrounding code can be handled afterward *)
  iApply (wp_prefix_masked_key N InsertFrontKey node_param null key_param ptr_param addr 0 i key ptr old new header [] (original ++ next :: unused) (* iApply uses wp_prefix_masked_key for the masked-key store under the prefix invariant *)
    header.(Image.Node.LeftmostPtr') (hd sentinel original).(Image.Record.Key') key
    Hcap Hmarker eq_refl Hmasked Hbounds eq_refl with "[$Hatomic $Hinv $Himage Hnode Hkey]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hkey) & Himage & %Hkey_old)".
  wp_pures.
  wp_apply (wp_insert_fence with "[//]") --no-auto.
  wp_pures.
  wp_bind (insert_store_with_locals InsertFrontPublish node_param null key_param ptr_param). (* wp_bind isolates the store publishing the pointer in the front slot so the surrounding code can be handled afterward *)
  iApply (wp_prefix_publish N InsertFrontPublish node_param null key_param ptr_param addr 0 i key ptr old new header [] original next unused (* iApply uses wp_prefix_publish for the pointer publication step under the prefix invariant *)
    Hkey_old Hwf_new Hcap Hnew Hnil Hptr Hnonnull Hunique Hptr_fresh Hbounds eq_refl
    with "[$Hatomic $Hinv $Himage Hnode Hptr]").
  { rewrite /insert_store_locals /=. iFrame. }
  iNext. iIntros "((Hnode & Hptr) & Himage & %Hpublished)".
  pose proof (insert_published_from_layout old new header original [] original sentinel next unused key ptr (* pose proof uses insert_published_from_layout to derive the published-image conditions from the updated record layout *)
    Hready eq_refl Hnew Hpublished) as Hfinish.
  iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  wp_auto.
  assert (Hzero : sint.Z (W64 0) = 0%Z) by reflexivity.
  rewrite Hzero decide_True; last exact (conj (Z.le_refl 0) Hbounds).
  wp_pures.
  wp_apply (wp_insert_flush with "[//]") --no-auto. (* wp_apply uses wp_insert_flush for the modeled flush call on the selected record *)
  wp_pures.
  iApply "HΦ". rewrite /prefix_image_share. iFrame. done.
Qed.

Local Lemma wp_prefix_shift_loop N node_param key_param ptr_param inserted_param i_param addr (* {the prefix invariant, writer's loop image share, and a found-branch contract} generated shift loop {returns either the front-insert layout or the found branch's postcondition} *)
    old new header original sentinel next unused (key : w64) (ptr : loc)
    start_prefix start_shifted (start_i : w64) (Q : iProp Σ) :
  new.(node_capacity) = old.(node_capacity) ->
  insert_ready old header original sentinel next unused ->
  insert_loop_head old header original start_prefix start_shifted sentinel next unused key start_i ->
  is_pkg_init atomic ∗ insert_prefix_inv N addr old new ∗
  insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr start_i ∗
  owns_prefix_image addr (write_image header (insert_loop_records start_prefix start_shifted sentinel next unused)) -∗
  □ (∀ i prefix source shifted,
    ⌜insert_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ∧
       (uint.Z source.(Image.Record.Key') <= uint.Z key)%Z⌝ -∗
    insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i -∗
    owns_prefix_image addr (write_image header (insert_loop_records (prefix ++ [source]) shifted sentinel next unused)) -∗
    WP FASTInsert_found_body node_param key_param ptr_param inserted_param i_param
      {{ result, ⌜result = break_val⌝ ∗ Q }}) -∗
  WP FASTInsert_for node_param key_param ptr_param inserted_param i_param
    {{ result, ⌜result = execute_val⌝ ∗
      ((∃ i, ⌜insert_loop_head old header original [] original sentinel next unused key i⌝ ∗
             insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i ∗
             owns_prefix_image addr (write_image header (insert_loop_records [] original sentinel next unused))) ∨ Q) }}.
Proof.
  intros Hcap Hready Hstart.
  iIntros "(#Hatomic & #Hinv & (Hnode & Hkey & Hptr & Hinserted & Hindex) & Himage) #Hfound".
  iAssert (∃ (i : w64) prefix shifted, (* iAssert packages the loop layout and locals together with the writer’s image share *)
      "%Hhead" ∷ ⌜insert_loop_head old header original prefix shifted sentinel next unused key i⌝ ∗
      "Hnode" ∷ node_param ↦ addr ∗ "Hkey" ∷ key_param ↦ key ∗ "Hptr" ∷ ptr_param ↦ ptr ∗
      "Hinserted" ∷ inserted_param ↦ false ∗ "Hindex" ∷ i_param ↦ i ∗
      "Himage" ∷ owns_prefix_image addr (write_image header (insert_loop_records prefix shifted sentinel next unused)))%I
    with "[Hnode Hkey Hptr Hinserted Hindex Himage]" as "HI".
  { iExists start_i, start_prefix, start_shifted. rewrite /named. iFrame. done. }
  rewrite /FASTInsert_for /subst_insert_loop /insert_for_code /=.
  wp_pures.
  wp_for "HI". (* wp_for uses the loop rule, establishing the body from the supplied loop invariant *)
  rename prefix0 into unshifted.
  assert (Hzero : sint.Z (W64 0) = 0%Z) by reflexivity.
  rewrite Hzero.
  wp_if_destruct. (* wp_if_destruct verifies the two generated conditional branches under their respective tests *)
  - destruct unshifted as [|source prefix] using rev_ind.
    { destruct Hhead as (_ & _ & Hindex & _). simpl in Hindex. exfalso. lia. }
    destruct (insert_loop_ready_bounds _ _ _ _ _ _ _ _ _ _ Hready Hhead) as (_ & Hnext & Hlen).
    assert (Hi : sint.Z i = Z.of_nat (length prefix)).
    { destruct Hhead as (_ & _ & Hindex & _). rewrite length_app /= in Hindex. lia. }
    assert (Hlookup : insert_loop_records (prefix ++ [source]) shifted sentinel next unused !!
      length prefix = Some source).
    { unfold insert_loop_records. rewrite <- app_assoc. by apply list_lookup_middle. } (* apply uses list_lookup_middle for the lookup rule at the index immediately after the prefix *)
    iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
    iEval (unfold prefix_records_share) in "Hslots".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hslots") as "([HsourceKey HsourcePtr] & Hput)". (* iDestruct uses big_sepL_lookup_acc for access to one record in the separating conjunction, with a way to rebuild it *)
    wp_auto.
    rewrite Hi decide_True; last (rewrite length_app /= in Hlen; lia).
    wp_auto.
    iDestruct ("Hput" with "[$HsourceKey $HsourcePtr]") as "Hslots".
    iAssert (owns_prefix_image addr (write_image header (insert_loop_records (prefix ++ [source]) shifted sentinel next unused))) (* iAssert reassembles the fields, records, and layout as the writer’s half-image resource *)
      with "[Hrecords Hfields Hslots]" as "Himage".
    { rewrite /prefix_image_share /=. by iFrame. }
    case_bool_decide as Hgreater. (* case_bool_decide splits the Boolean test and introduces its corresponding fact in each branch *)
    + wp_pures.
      iApply (wp_prefix_shift_iteration N _ _ _ old new _ _ _ _ _ _ _ _ _ _ (* iApply uses wp_prefix_shift_iteration, which shows that shift one record while preserving the loop conditions and the prefix invariant *)
        Hcap Hready Hhead Hgreater with "[$Hatomic $Hinv $Hnode $Hindex $Himage]").
      iNext. iIntros "(Hnode & Hindex & Himage & %Hnext_head)".
      wp_for_post. (* wp_for_post uses the loop-post rule, returning to the next iteration with the reestablished invariant *)
      iExists (word.sub i (W64 1)), prefix, (source :: shifted).
      rewrite /named. iFrame. done.
    + wp_pures.
      iPoseProof ("Hfound" $! i prefix source shifted with "[] [Hnode Hkey Hptr Hinserted Hindex] Himage") as "Hbranch".
      { iPureIntro. split; first exact Hhead. lia. }
      { rewrite /insert_for_locals. by iFrame. }
      iApply (wp_wand with "Hbranch"). (* iApply with wp_wand connects publication in the selected branch to the loop exit rule *)
      iIntros (result) "(-> & HQ)".
      iApply wp_for_post_break. iSplit; first done. by iRight. (* iApply uses wp_for_post_break for the loop-exit rule, transferring the break result to the continuation *)
  - assert (Hempty : unshifted = []).
    { destruct Hhead as (_ & _ & Hindex & _). destruct unshifted; [reflexivity | simpl in Hindex; exfalso; lia]. }
    subst unshifted.
    assert (Horiginal : original = shifted) by exact (proj1 Hhead).
    subst shifted.
    iSplit; first done. iLeft. iExists i. rewrite /insert_for_locals. iFrame. done.
Qed.

Local Lemma wp_prefix_loop_entry_shifts N node_param key_param ptr_param addr (* {an insert-ready image share and continuations for the found position and the after-loop code} generated prefix loop entry {initializes the loop and hands its result and writer resources to the continuation} *)
    old new header original sentinel next unused (key : w64) (ptr : loc)
    (Q : loc -> loc -> iProp Σ) (Φ : val -> iProp Σ) :
  new.(node_capacity) = old.(node_capacity) ->
  insert_ready old header original sentinel next unused ->
  is_pkg_init atomic ∗ insert_prefix_inv N addr old new ∗ node_param ↦ addr ∗ key_param ↦ key ∗ ptr_param ↦ ptr ∗
  owns_prefix_image addr (write_image header (original ++ sentinel :: next :: unused)) -∗
  (∀ inserted_param i_param, □ (∀ i prefix source shifted,
    ⌜insert_loop_head old header original (prefix ++ [source]) shifted sentinel next unused key i ∧
       (uint.Z source.(Image.Record.Key') <= uint.Z key)%Z⌝ -∗
    insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i -∗
    owns_prefix_image addr (write_image header (insert_loop_records (prefix ++ [source]) shifted sentinel next unused)) -∗
    WP FASTInsert_found_body node_param key_param ptr_param inserted_param i_param
      {{ result, ⌜result = break_val⌝ ∗ Q inserted_param i_param }})) -∗
  (∀ inserted_param i_param,
    ((∃ i, ⌜insert_loop_head old header original [] original sentinel next unused key i⌝ ∗
       insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i ∗
       owns_prefix_image addr (write_image header (insert_loop_records [] original sentinel next unused))) ∨
      Q inserted_param i_param) -∗
    WP FASTInsert_after_for node_param key_param ptr_param inserted_param {{ Φ }}) -∗
  WP FASTInsert_loop_entry node_param key_param ptr_param {{ Φ }}.
Proof.
  intros Hcap Hready.
  pose proof (insert_loop_ready_at_start _ _ _ _ _ _ key Hready) as Hstart. (* pose proof uses insert_loop_ready_at_start, which shows that the loop invariant holds when scanning starts at the last original record *)
  iIntros "(#Hatomic & #Hinv & Hnode & Hkey & Hptr & Himage) #Hfound Hfinish".
  rewrite /FASTInsert_loop_entry /insert_remainder /=.
  iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
  wp_pures. wp_alloc inserted_param as "Hinserted".
  wp_pures. wp_store.
  wp_pures. wp_alloc i_param as "Hindex".
  wp_pures. wp_load. wp_pures. wp_load. wp_pures. wp_store.
  iAssert (owns_prefix_image addr (write_image header (insert_loop_records original [] sentinel next unused))) (* iAssert reassembles the fields, records, and layout as the writer’s half-image resource *)
    with "[Hrecords Hleft Hsibling Hcount Hcapacity Hdirection Hslots]" as "Himage".
  { rewrite /prefix_image_share /prefix_fields_share /insert_loop_records /=. by iFrame. }
  do 4 wp_pure.
  wp_bind (FASTInsert_for node_param key_param ptr_param inserted_param i_param). (* wp_bind isolates the generated insertion loop so the surrounding code can be handled afterward *)
  iApply (wp_wand with "[Hnode Hkey Hptr Hinserted Hindex Himage]"). (* iApply with wp_wand connects the established WP to the postcondition expected by the surrounding code *)
  {
    iApply (wp_prefix_shift_loop N node_param key_param ptr_param inserted_param i_param addr old new (* iApply uses wp_prefix_shift_loop to run the generated shift loop while maintaining the prefix invariant *)
      header original sentinel next unused key ptr original [] _ (Q inserted_param i_param) Hcap Hready Hstart
      with "[$Hatomic $Hinv $Himage Hnode Hkey Hptr Hinserted Hindex]").
    { rewrite /insert_for_locals. by iFrame. }
    iApply "Hfound".
  }
  iIntros (result) "(-> & Hexit)".
  iSpecialize ("Hfinish" $! inserted_param i_param with "Hexit").
  do 3 wp_pure.
  iExact "Hfinish".
Qed.

End InsertPrefixStores.

Section InsertPrefixCall. (* prove the whole call while keeping the node observable through the prefix invariant *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics} {fast_sem : AtomicFast.Assumptions} (* assume the Go and generated FAST semantics, with atomic operations and the Go mutex package used by this section *)
        {atomic_sem : atomic.Assumptions} {sync_sem : GoSync.Assumptions}.
Collection PrefixCallSemantics := sem + fast_sem + atomic_sem + sync_sem. (* group the Go, FAST, atomic operation and mutex assumptions for this section *)
Local Set Default Proof Using "PrefixCallSemantics". (* use the named assumptions as the default for proofs in this section *)

Local Lemma wp_prefix_success_exit N node_param addr old new header records : (* {the prefix invariant, a published image share, and the held mutex} generated success exit {maintains the image invariant through the count increment and mutex release} *)
  new.(node_capacity) = old.(node_capacity) ->
  insert_published new header records ->
  is_pkg_init atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗
  is_Mutex addr.[AtomicFast.Node.t, "Lock"] True ∗ own_Mutex addr.[AtomicFast.Node.t, "Lock"] ∗
  insert_prefix_inv N addr old new ∗ node_param ↦ addr ∗ owns_prefix_image addr (write_image header records) -∗
  WP FASTInsert_success_exit node_param {{ _, True }}.
Proof.
  intros Hcap Hpublished.
  iIntros "(#Hatomic & #Hsync & #Hmutex & Hlocked & #Hinv & Hnode & Himage)".
  rewrite /FASTInsert_success_exit /insert_exit_code /=.
  wp_bind (insert_store_with_locals InsertCount node_param null null null). (* wp_bind isolates the final count update so the surrounding code can be handled afterward *)
  iApply (wp_prefix_finish_count N node_param addr old new header records Hcap Hpublished (* iApply uses wp_prefix_finish_count to update the count while keeping the newly published contents recoverable *)
    with "[$Hatomic $Hinv $Hnode $Himage]").
  iNext. iIntros "(Hnode & Himage & %Hclean)".
  wp_auto.
  wp_apply (wp_Mutex__Unlock with "[$Hsync $Hmutex $Hlocked //]"). (* wp_apply uses wp_Mutex__Unlock for mutex release, returning the protected resources to the mutex *)
  wp_pures. done.
Qed.

Local Lemma wp_prefix_after_loop N node_param key_param ptr_param inserted_param i_param addr (* {the prefix invariant, held mutex, and either the front-insert layout or the published image} generated after-loop code {completes the legal insert while maintaining the old-or-new invariant} *)
    old new header original sentinel next unused (key : w64) (ptr : loc) :
  insert_ready old header original sentinel next unused ->
  insert_step addr key ptr old true new ->
  ptr ≠ header.(Image.Node.LeftmostPtr') ->
  is_pkg_init atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗
  is_Mutex addr.[AtomicFast.Node.t, "Lock"] True ∗ own_Mutex addr.[AtomicFast.Node.t, "Lock"] ∗
  insert_prefix_inv N addr old new ∗
  ((∃ i, ⌜insert_loop_head old header original [] original sentinel next unused key i⌝ ∗
    insert_for_locals node_param key_param ptr_param inserted_param i_param addr key ptr i ∗
    owns_prefix_image addr (write_image header (insert_loop_records [] original sentinel next unused))) ∨
    insert_prefix_published node_param key_param ptr_param inserted_param addr key ptr new header) -∗
  WP FASTInsert_after_for node_param key_param ptr_param inserted_param {{ _, True }}.
Proof.
  intros Hready Hstep Hfresh_marker.
  assert (Hcap : new.(node_capacity) = old.(node_capacity)).
  { apply insert_step_success_iff in Hstep as (_ & _ & _ & _ & _ & _ & ->). reflexivity. } (* apply uses insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
  iIntros "(#Hatomic & #Hsync & #Hmutex & Hlocked & #Hinv & Hexit)".
  rewrite /FASTInsert_after_for /subst_insert_loop /insert_after_for_code /=.
  wp_bind (if: _ then _ else _)%E. (* wp_bind isolates the next conditional, keeping its continuation separate so the surrounding code can be handled afterward *)
  set (after_front := (λ result : val,
    ⌜result = execute_val⌝ ∗ node_param ↦ addr ∗
    ∃ records, owns_prefix_image addr (write_image header records) ∗ ⌜insert_published new header records⌝)%I).
  iApply (wp_wand _ _ _ after_front with "[Hexit]"). (* iApply with wp_wand gives the optional front-insert branch the postcondition required by the common exit *)
  - iDestruct "Hexit" as "[(%i & %Hhead & Hlocals & Himage) | Hpublished]".
    + iDestruct "Hlocals" as "(Hnode & Hkey & Hptr & Hinserted & Hindex)".
      wp_pures. wp_load. wp_pures.
      iApply (wp_prefix_front_body N node_param key_param ptr_param addr old new header (* iApply uses wp_prefix_front_body to publish at the front while preserving the prefix invariant at each store *)
        original sentinel next unused key i ptr Hready Hhead Hstep Hfresh_marker
        with "[$Hatomic $Hinv $Hnode $Hkey $Hptr $Himage]").
      iNext. iIntros "(Hnode & Hkey & Hptr & Himage & %Hpublished)".
      subst after_front. iSplit; first done. iFrame "Hnode". iExists _. iFrame. done.
    + iDestruct "Hpublished" as (records) "(Hnode & Hkey & Hptr & Hinserted & Himage & %Hpublished)".
      wp_pures. wp_load. wp_pures.
      subst after_front. iSplit; first done. iFrame "Hnode". iExists records. iFrame. done.
  - iIntros (result) "(-> & Hnode & %records & Himage & %Hpublished)".
    do 3 wp_pure.
    iApply (wp_prefix_success_exit N node_param addr old new header records Hcap Hpublished (* iApply uses wp_prefix_success_exit to finish a successful insertion, unlock the node, and return true while maintaining the prefix invariant *)
      with "[$Hatomic $Hsync $Hmutex $Hlocked $Hinv $Hnode $Himage]").
Qed.

(** single invocation from a clean initial node. The writer owns one
    share throughout and the other share remains available for the
    adequacy observer at every reachable configuration *)
Local Lemma wp_FASTInsert_prefix N addr (key : w64) (ptr : loc) old new ok header records : (* {a legal abstract insert, clean starting image, fresh marker-distinct pointer, and an initialized prefix invariant} generated FASTInsert call {the weakest-precondition proof maintains the old-or-new invariant on either return path} *)
  insert_step addr key ptr old ok new ->
  insert_entry_image addr old (write_image header records) ->
  ptr ≠ header.(Image.Node.LeftmostPtr') ->
  is_pkg_init atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗ is_Mutex addr.[AtomicFast.Node.t, "Lock"] True ∗
  insert_prefix_inv N addr old new ∗ owns_prefix_image addr (write_image header records) -∗
  WP @! AtomicFast.FASTInsert #addr #key #ptr {{ _, True }}.
Proof.
  intros Hstep Hentry Hfresh_marker.
  assert (Hcap : new.(node_capacity) = old.(node_capacity)).
  {
    destruct ok.
    - apply insert_step_success_iff in Hstep as (_ & _ & _ & _ & _ & _ & ->). reflexivity. (* apply uses insert_step_success_iff for the success rule, which identifies the updated abstract contents *)
    - apply insert_step_full_iff in Hstep as (_ & _ & _ & _ & _ & _ & ->). reflexivity. (* apply uses insert_step_full_iff for the full-node rule, which identifies the unchanged abstract state *)
  }
  destruct Hentry as (Haddr & Hclean & Hmarker & Hslice).
  cbn [write_image image_node image_records] in Hclean, Hmarker, Hslice.
  pose proof Hclean as ((Hwf & Hsibling & Hcapacity & Hlength & _) & Hcount & _).
  pose proof Hwf as (_ & Hcapbounds & Hused & _).
  iIntros "(#Hatomic & #Hsync & #Hmutex & #Hinv & Himage)".
  wp_func_call. wp_call. wp_auto.
  wp_apply (wp_Mutex__Lock with "[$Hsync $Hmutex]") as "(Hlocked & _)" --no-auto. (* wp_apply uses wp_Mutex__Lock for mutex acquisition, obtaining the lock token and the resources it protects *)
  iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
  iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
  rewrite Hsibling.
  wp_auto.
  destruct (bool_decide_reflect (* destruct turns the generated Boolean branch test into pure hypotheses for its two outcomes *)
    (sint.Z header.(Image.Node.Cnt') < sint.Z header.(Image.Node.NodeCapacity'))%Z)
    as [Hroom | Hfullcount].
  - wp_pure.
    wp_bind (if: Convert go.untyped_bool go.bool _ then _ else _)%E. (* wp_bind isolates the generated conditional before the next insert step so the surrounding code can be handled afterward *)
    set (at_join := (λ result : val, ⌜result = execute_val⌝ ∗ node_ptr ↦ addr ∗
      ∃ updated, ⌜updated = header ∨ updated = add_direction header (W64 1)⌝ ∗
      owns_prefix_image addr (write_image updated records))%I).
    iApply (wp_wand _ _ _ at_join with "[node Hrecords Hleft Hsibling Hcount Hcapacity Hdirection Hslots]"). (* iApply with wp_wand connects the established WP to the postcondition expected by the surrounding code *)
    + wp_auto.
      case_bool_decide as Hodd. (* case_bool_decide splits the Boolean test and introduces its corresponding fact in each branch *)
      * wp_auto. case_bool_decide as Hmax.
        -- wp_pures. subst at_join. iSplit; first done. iFrame "node".
           iExists header. iSplit; first by iPureIntro; left.
           rewrite /prefix_image_share /prefix_fields_share /= Hsibling. iFrame.
        -- wp_pures.
           iAssert (owns_prefix_image addr (write_image header records)) with "[-node]" as "Himage". (* iAssert reassembles the fields, records, and layout as the writer’s half-image resource *)
           { rewrite /prefix_image_share /prefix_fields_share /= Hsibling. iFrame. }
           wp_bind (insert_store_with_locals InsertDirection node_ptr null key_ptr ptr_ptr). (* wp_bind isolates the direction counter update so the surrounding code can be handled afterward *)
           iApply (wp_prefix_add_direction N node_ptr addr old new header records Hcap (proj1 Hclean) (* iApply uses wp_prefix_add_direction, which shows that the generated direction update preserves the old contents in the prefix invariant *)
             with "[$Hatomic $Hinv $node $Himage]").
           iNext. iIntros "(Hnode & Himage)".
           wp_pures. subst at_join. iSplit; first done. iFrame "Hnode".
           iExists (add_direction header (W64 1)). iSplit; first by iPureIntro; right.
           iFrame.
      * wp_pures. subst at_join. iSplit; first done. iFrame "node".
        iExists header. iSplit; first by iPureIntro; left.
        rewrite /prefix_image_share /prefix_fields_share /= Hsibling. iFrame.
    + iIntros (result) "(-> & Hnode & %updated & %Hupdated & Himage)".
      wp_pures.
      assert (Hroom_nat : (length old.(node_valid_pairs) < old.(node_capacity))%nat) by lia.
      destruct (clean_entry_layout old header records Hclean)
        as (entries & sentinel & unused & -> & Hentries & Hnil & Hnonnull & Hunique).
      destruct (prepare_insert_has_spare old header entries sentinel unused (proj1 Hclean) Hentries Hroom_nat)
        as (spare & unused' & ->).
      assert (Hsafe : recoverable_node_image old updated (entries ++ sentinel :: spare :: unused')).
      { destruct Hupdated as [-> | ->]; [exact (proj1 Hclean) | by apply recoverable_node_image_add_direction, Hclean]. } (* apply uses recoverable_node_image_add_direction for recoverability after changing just the direction field *)
      assert (Hsame : updated.(Image.Node.Cnt') = header.(Image.Node.Cnt') ∧
        updated.(Image.Node.Records') = header.(Image.Node.Records') ∧
        updated.(Image.Node.LeftmostPtr') = header.(Image.Node.LeftmostPtr')).
      { destruct Hupdated as [-> | ->]; done. }
      destruct Hsame as (Hcnt_eq & Hrec_eq & Hleft_eq).
      assert (Hnext_count : sint.Z (word.add updated.(Image.Node.Cnt') (W64 1)) = Z.of_nat (S (length entries))).
      { rewrite Hcnt_eq. rewrite Hentries. word. }
      assert (Hbounds : insert_store_bounds InsertSentinel
        (write_image updated (entries ++ sentinel :: spare :: unused')) (length entries) (W64 0)).
      { cbn [insert_store_bounds write_image image_node]. rewrite Hrec_eq.
        split; [rewrite Hcnt_eq Hcount Hentries; reflexivity | split; first exact Hnext_count].
        rewrite Hslice length_app /=. lia. }
      assert (Hunique' : NoDup (updated.(Image.Node.LeftmostPtr') :: map Image.Record.Ptr' entries))
        by now rewrite Hleft_eq.
      wp_bind (insert_store_with_locals InsertSentinel node_ptr null key_ptr ptr_ptr). (* wp_bind isolates the store preparing the next sentinel so the surrounding code can be handled afterward *)
      iApply (wp_prefix_prepare_sentinel N node_ptr addr old new updated entries sentinel spare unused' (* iApply uses wp_prefix_prepare_sentinel to prepare the next sentinel while keeping the old contents recoverable in the prefix invariant *)
        Hcap Hnil Hnonnull Hunique' Hsafe Hbounds with "[$Hatomic $Hinv $Hnode $Himage]").
      iNext. iIntros "(Hnode & Himage & %Hprepared)".
      wp_pures.
      wp_apply (wp_insert_fence with "[//]") --no-auto. (* wp_apply uses wp_insert_fence for the modeled fence step with no change to the owned image *)
      iDestruct "Himage" as "(Hrecords & Hfields & Hslots)".
      iDestruct "Hfields" as "(Hleft & Hsibling & Hcount & Hcapacity & Hdirection)".
      wp_auto.
      wp_apply (wp_insert_cacheline_boundary with "[//]") as (boundary) "_" --no-auto. (* wp_apply uses wp_insert_cacheline_boundary for the cache-line boundary test on the record index *)
      wp_bind (if: #boundary then _ else _)%E. (* wp_bind isolates the conditional cache-line flush so the surrounding code can be handled afterward *)
      set (after_flush := (λ result : val,
        ⌜result = execute_val⌝ ∗ node_ptr ↦ addr ∗
        addr.[AtomicFast.Node.t, "Cnt"] ↦{#1/2} updated.(Image.Node.Cnt') ∗
        addr.[AtomicFast.Node.t, "Records"] ↦{#1/2} updated.(Image.Node.Records'))%I).
      iApply (wp_wand _ _ _ after_flush with "[Hnode Hcount Hrecords]").
      * destruct boundary.
        -- wp_auto.
           assert (Hlast : (Z.of_nat (S (length entries)) < sint.Z updated.(Image.Node.Records').(slice.len))%Z)
             by exact (proj2 (proj2 Hbounds)).
           rewrite Hnext_count decide_True; last lia.
           wp_pures.
           wp_apply (wp_insert_flush with "[//]") --no-auto. (* wp_apply uses wp_insert_flush for the modeled flush call on the selected record *)
           wp_pures. subst after_flush. by iFrame.
        -- wp_pures. subst after_flush. by iFrame.
      * iIntros (result) "(-> & Hnode & Hcount & Hrecords)".
        set (next := Image.Record.mk spare.(Image.Record.Key') null).
        assert (Hready : insert_ready old updated entries sentinel next unused').
        {
          unfold insert_ready.
          assert (Hbeforecount : sint.Z updated.(Image.Node.Cnt') = Z.of_nat (length entries))
            by exact (proj1 Hbounds).
          assert (Hnewslice : sint.Z updated.(Image.Node.Records').(slice.len) =
            Z.of_nat (length (entries ++ sentinel :: next :: unused')))
            by (rewrite Hrec_eq Hslice !length_app; reflexivity).
          assert (Hnewmarker : updated.(Image.Node.LeftmostPtr') ≠ null) by now rewrite Hleft_eq.
          repeat first [assumption | reflexivity | split]. lia.
        }
        assert (Hsuccess : ok = true).
        {
          destruct ok; first reflexivity.
          apply insert_step_full_iff in Hstep as (_ & _ & _ & _ & _ & Hfull & _). lia.
        }
        subst ok.
        assert (Hupdated_fresh : ptr ≠ updated.(Image.Node.LeftmostPtr')) by now rewrite Hleft_eq.
        iAssert (owns_prefix_image addr (write_image updated (entries ++ sentinel :: next :: unused')))
          with "[Hrecords Hleft Hsibling Hcount Hcapacity Hdirection Hslots]" as "Himage".
        { rewrite /prefix_image_share /prefix_fields_share /=. iFrame. }
        do 3 wp_pure.
        iApply (wp_prefix_loop_entry_shifts N node_ptr key_ptr ptr_ptr addr old new updated (* iApply uses wp_prefix_loop_entry_shifts to initialize and run the shift loop with the writer's half of the image *)
          entries sentinel next unused' key ptr
          (fun inserted_param _ => insert_prefix_published node_ptr key_ptr ptr_ptr inserted_param
            addr key ptr new updated) (fun _ => True%I) Hcap Hready
          with "[$Hatomic $Hinv $Hnode $key $ptr $Himage]").
        { iIntros (inserted_param i_param) "!#".
          iIntros (i prefix source shifted) "%Hbranch Hlocals Himage".
          destruct Hbranch as [Hhead Hle].
          wp_apply (wp_prefix_found_body N node_ptr key_ptr ptr_ptr inserted_param i_param addr old new updated (* wp_apply uses wp_prefix_found_body to publish at the position found by the loop while preserving the prefix invariant at each store *)
            entries prefix source shifted sentinel next unused' key i ptr
            Hready Hhead Hle Hstep Hupdated_fresh with "[$Hatomic $Hinv $Hlocals $Himage]").
          iIntros "Hpublished". by iFrame. }
        iIntros (inserted_param i_param) "Hexit".
        iApply (wp_prefix_after_loop N node_ptr key_ptr ptr_ptr inserted_param i_param addr old new updated (* iApply uses wp_prefix_after_loop to run the post-loop publication and exit code while maintaining the prefix invariant *)
          entries sentinel next unused' key ptr Hready Hstep Hupdated_fresh
          with "[$Hatomic $Hsync $Hmutex $Hlocked $Hinv $Hexit]").
  - wp_pure. wp_auto.
    wp_apply (wp_Mutex__Unlock with "[$Hsync $Hmutex $Hlocked //]"). (* wp_apply uses wp_Mutex__Unlock for mutex release, returning the protected resources to the mutex *)
    wp_pures. done.
Qed.

End InsertPrefixCall.

From Perennial.program_logic Require Import crash_adequacy recovery_adequacy. (* use Perennial adequacy rules to connect the program proof to concrete executions *)

Section InsertPrefixInitialization. (* specify the initial proof resources needed for the reachable-prefix theorem *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}. (* assume a Goose heap model and semantics for external calls *)
Context {sem : go.Semantics}. (* fix the Go semantics used to interpret heap values and types *)

Definition FASTInsert_prefix_initial_resources initial global events addr image : iProp Σ := (* collect the state interpretations, initialized packages, unlocked mutex, and initial image ownership *)
  (state_interp initial 0 ∗ global_state_interp global 0 1%Qp ∅ events ∗
   is_pkg_init New.code.sync.atomic.pkg_id.atomic ∗ is_pkg_init New.code.sync.pkg_id.sync ∗
   addr.[AtomicFast.Node.t, "Lock"] ↦ (zero_val GoSync.Mutex.t) ∗ owns_write_image addr image)%I.

End InsertPrefixInitialization.

(** the strong adequacy theorem in Perennial supplies the concrete final state interpretation at an arbitrary stopping point of the actual call.
    Initialization supplies the ordinary Goose resources for the initial
    heap and packages. The proof allocates and maintains the node invariant *)
Theorem FASTInsert_reachable_prefix (* {a legal abstract insert, clean initial image, pointer distinct from the marker, and initialized execution resources} any reachable prefix of FASTInsert {the concrete heap contains a recoverable image of the old or new abstract state} *)
    `{ffi_sem : ffi_semantics} `{!ffi_interp ffi}
    {go_gctx : GoGlobalContext} {go_lctx : GoLocalContext} {sem : go.Semantics}
    {fast_sem : AtomicFast.Assumptions} {atomic_sem : atomic.Assumptions} {sync_sem : GoSync.Assumptions}
    Σ `{!all.allG Σ, !invGpreS Σ, !crashGpreS Σ}
    (addr : loc) (key : w64) (ptr : loc) old new ok image
    (initial : @lang.state ext ffi) (global : @lang.global_state ffi)
    (threads : list (@lang.goose_lang.expr ext)) (final : @lang.state ext ffi)
    (global' : @lang.global_state ffi) :
  insert_step addr key ptr old ok new ->
  insert_entry_image addr old image ->
  ptr ≠ image.(image_node).(Image.Node.LeftmostPtr') ->
  (forall (Hinv : invGS Σ) (Hc : crashGS Σ) (events : list (@lang.observation ext)),
    ⊢ |={⊤}=> ∃ (Hg : @gooseGlobalGS ext ffi ffi_interp0 Σ)
                  (Hl : @gooseLocalGS ext ffi ffi_interp0 Σ)
                  (Hgo : @goose_go_local_context ext ffi ffi_interp0 Σ Hl = go_lctx),
      let hG := @HeapGS ext ffi ffi_interp0 Σ ltac:(typeclasses eauto) Hg Hl go_gctx in
      let hsem := eq_rect go_lctx (fun lc => @go.Semantics ext lc go_gctx) sem _ (eq_sym Hgo) in
      ⌜@goose_invGS ext ffi ffi_interp0 Σ Hg = Hinv ∧
        @goose_crashGS ext ffi ffi_interp0 Σ Hl = Hc⌝ ∗
      @FASTInsert_prefix_initial_resources ext ffi ffi_interp0 Σ hG ffi_sem hsem initial global events addr image) ->
  rtc (erased_step (Λ := goose_lang)) ([( @! AtomicFast.FASTInsert #addr #key #ptr)%E], (initial, global))
    (threads, (final, global')) ->
  FASTInsert_state_is_good addr old new final.
Proof.
  intros Hstep Hentry Hfresh Hinit (n & events & Hsteps)%erased_steps_nsteps. (* intros uses erased_steps_nsteps to expose the length and observations of the concrete prefix *)
  set (f := fun k => (3 ^ (k + 1))%nat).
  set (g := fun k => (10 * (k + 1))%nat).
  set (e := (@! AtomicFast.FASTInsert #addr #key #ptr)%E) in Hsteps.
  set (N := nroot.@"fast-insert-image").
  eapply (step_fupdN_fresh_soundness (Λ := goose_lang) (Σ := Σ) _ [] 0 (* eapply invokes Iris soundness with the step credits for the given execution length *)
    (crash_adequacy.steps_sum f g 0 n) 1 f g).
  intros Hinv Hc. iIntros "HNC".
  iMod (Hinit Hinv Hc events) as (Hg Hl Hgo Hcontexts) "Hinit". (* iMod obtains the initial Goose heap, package, and lock resources from the theorem premise *)
  destruct Hcontexts as (Hginv & Hlocal).
  subst Hinv Hc go_lctx.
  pose (hG := @HeapGS ext ffi ffi_interp0 Σ ltac:(typeclasses eauto) Hg Hl go_gctx).
  iDestruct "Hinit" as "(Hstate & Hglobal & #Hatomic & #Hsync & Hlock & Himage)".
  iMod (init_Mutex True with "Hlock []") as "#Hmutex"; first done. (* iMod initializes the Go mutex with the resources it will protect *)
  pose proof Hentry as (_ & Hclean & _ & Hlength).
  iMod (init_insert_prefix_inv N addr old new image Hlength (or_introl (proj1 Hclean)) (* iMod initializes the old-or-new invariant and leaves the writer its separate image share *)
    with "Himage") as "[#Himage_inv Himage]".
  iAssert (WP e {{ _, True }})%I with "[Himage]" as "Hwp". (* iAssert states the weakest precondition for the isolated call while its invariant tracks the image *)
  { destruct image as [header records].
    iApply (wp_FASTInsert_prefix N addr key ptr old new ok header records
      Hstep Hentry Hfresh with "[$Hatomic $Hsync $Hmutex $Himage_inv $Himage]"). }
  iModIntro.
  iExists (goose_irisGS (G := Hg)), (goose_generationGS (L := Hl)).
  do 4 iExists eq_refl.
  simpl step_fupdN_fresh. iModIntro. iIntros "Hcredits".
  iPoseProof (wp_wpc with "Hwp") as "Hwpc". (* iPoseProof lifts the ordinary WP to the WPC required by crash adequacy *)
  iEval (rewrite lc_split) in "Hcredits".
  iDestruct "Hcredits" as "[Hcredits _]".
  iPoseProof (wptp_strong_adequacy _ _ [] NotStuck n e [] events threads (* iPoseProof applies strong adequacy to the concrete steps and obtains their final state interpretation *)
    initial global 0 1%Qp ∅ final global' Hsteps with
    "Hstate [Hglobal] Hwpc [] HNC Hcredits") as "Hrun".
  { by rewrite app_nil_r. }
  { done. }
  iMod "Hrun". iModIntro.
  iApply (step_fupd2N_wand with "Hrun").
  iIntros "Hrun". iMod "Hrun" as (e' forks ->) "(Hstate & _)". (* iMod opens the adequacy result and recovers the concrete heap interpretation *)
  simpl. iMod (insert_prefix_inv_observe N addr old new final _ with "Himage_inv Hstate") as "$". (* iMod combines the final heap interpretation with the invariant to prove the old-or-new image property *)
  iApply fupd2_mask_intro; set_solver.
Qed.


