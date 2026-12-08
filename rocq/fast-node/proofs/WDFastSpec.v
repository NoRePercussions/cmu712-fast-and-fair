(** the single-node insert specification specializes [FastSpec.v] for the header and record types
    generated from [fast_bugfree_writeatomic.go] *)

From Perennial.goose_lang Require Import locations. (* use Goose heap addresses and the nil location *)
From Perennial.Helpers Require Import Integers. (* use fixed-width words and their signed and unsigned integer interpretations *)
From stdpp Require Import sorting. (* use sorted-list definitions and lemmas for the key order proofs *)
From Demo Require Import fast_bugfree_writeatomic. (* use the generated header and record types for the write-atomic implementation *)

Record State := { (* store the address, capacity, and valid key-pointer pairs of one abstract FAST node *)
  node_addr : loc;
  node_capacity : nat;
  node_valid_pairs : list (w64 * loc);
}.

Definition state_wf (s : State) : Prop := (* require a non-nil address, a valid capacity, ordered keys, and distinct non-nil pointers *)
  s.(node_addr) <> null /\
  (0 < Z.of_nat s.(node_capacity) < 2^63 - 1)%Z /\
  (length s.(node_valid_pairs) <= s.(node_capacity))%nat /\
  StronglySorted Z.lt (map (fun entry => uint.Z (fst entry)) s.(node_valid_pairs)) /\
  ~ In null (map snd s.(node_valid_pairs)) /\
  NoDup (map snd s.(node_valid_pairs)).

Record node_image := { (* describe a concrete node at one instant by bundling its header and record slots *)
  image_node : fast.Node.t;
  image_records : list fast.Record.t
}.

Fixpoint valid_pairs (left_ptr : loc) (phys_records : list fast.Record.t) : list (w64 * loc) := (* decode visible key-pointer pairs, skipping masked slots and stopping at the first nil right pointer or the end of the list *)
  match phys_records with
  | nil => nil
  | record :: rest =>
      let right_ptr := record.(fast.Record.Ptr') in
      if decide (right_ptr = null) then nil
      else
        let tail := valid_pairs right_ptr rest in
        if decide (left_ptr = right_ptr) then tail
        else (record.(fast.Record.Key'), right_ptr) :: tail
  end.

(** an intermediate write can leave one adjacent pair of equal pointers. The masked key is skipped,
    so the decoded pairs still agree with the abstract state *)
Definition recoverable_node_image (s : State) (node : fast.Node.t) (phys_records : list fast.Record.t) : Prop := (* check that the header and record layout decode to the abstract state and meet the recoverable-image conditions *)
  state_wf s /\
  node.(fast.Node.SiblingPtr') = null /\
  sint.Z node.(fast.Node.NodeCapacity') = Z.of_nat s.(node_capacity) /\
  length phys_records = S s.(node_capacity) /\
  valid_pairs node.(fast.Node.LeftmostPtr') phys_records = s.(node_valid_pairs) /\
  exists entries sentinel unused,
    phys_records = entries ++ sentinel :: unused /\
    sentinel.(fast.Record.Ptr') = null /\
    ~ In null (map fast.Record.Ptr' entries) /\
    let ptrs := node.(fast.Node.LeftmostPtr') :: map fast.Record.Ptr' entries in
    (NoDup ptrs \/ exists before ptr after,
       ptrs = before ++ ptr :: ptr :: after /\ NoDup (before ++ ptr :: after)).

Definition clean_node_image (s : State) (node : fast.Node.t) (phys_records : list fast.Record.t) : Prop := (* require recoverable contents, a matching count, and a nil sentinel immediately after the valid entries *)
  recoverable_node_image s node phys_records /\
  sint.Z node.(fast.Node.Cnt') = Z.of_nat (length s.(node_valid_pairs)) /\
  exists sentinel, nth_error phys_records (length s.(node_valid_pairs)) = Some sentinel /\
                   sentinel.(fast.Record.Ptr') = null.

(** [search_spec] supplies the absent-key check for insertion. At capacity, the insert step returns false
    and preserves the node's abstract state *)
Definition search_spec (pairs : list (w64 * loc)) (key : w64) : option loc := (* search for one key (w64) in the valid pairs and return its pointer, if present (option loc) *)
  option_map snd (List.find (fun entry => bool_decide (fst entry = key)) pairs).

Fixpoint insert_spec (pairs : list (w64 * loc)) (key : w64) (ptr : loc) : list (w64 * loc) := (* given a fresh key and pointer, form the new list of valid pairs in key order *)
  match pairs with
  | nil => (key, ptr) :: nil
  | entry :: rest =>
      if Z.ltb (uint.Z key) (uint.Z (fst entry)) then (key, ptr) :: pairs
      else entry :: insert_spec rest key ptr
  end.

Definition node_state_with_valid_pair_values (s : State) (pairs : list (w64 * loc)) : State := (* return a new State with the supplied pairs, keeping the node address and capacity *)
  {| node_addr := s.(node_addr); node_capacity := s.(node_capacity); node_valid_pairs := pairs |}.

Definition insert_step (addr : loc) (key : w64) (ptr : loc) (* specify the abstract insert inputs, return value, and effect on the node *)
    (before : State) (ok : bool) (after : State) : Prop :=
  state_wf before /\
  let pairs := before.(node_valid_pairs) in
  addr = before.(node_addr) /\ search_spec pairs key = None /\
  ptr <> null /\ ~ In ptr (map snd pairs) /\
  if Nat.ltb (length pairs) before.(node_capacity) then
    ok = true /\ after = node_state_with_valid_pair_values before (insert_spec pairs key ptr)
  else ok = false /\ after = before.

Lemma search_spec_none_iff pairs key : (* {any list of pairs and a query key} search_spec {returns None exactly when the list contains no pair with that key} *)
  search_spec pairs key = None <-> forall ptr, ~ In (key, ptr) pairs.
Proof.
  induction pairs as [|[first_key first_ptr] rest IH].
  - cbn [search_spec List.find option_map In]. tauto.
  - unfold search_spec. cbn [List.find fst]. case_bool_decide as Hkey. (* case_bool_decide splits on whether the requested key is the first key *)
    + subst first_key. split; first discriminate.
      intros Habsent. exfalso. apply (Habsent first_ptr). now left.
    + fold (search_spec rest key). rewrite IH. cbn [In]. split. (* rewrite uses the induction hypothesis to reduce the miss condition to absence in the tail *)
      * intros Habsent ptr [Heq | Hin]; first congruence. exact (Habsent ptr Hin).
      * intros Habsent ptr Hin. apply (Habsent ptr). now right.
Qed.

Lemma insert_step_success_iff addr key ptr before after : (* {a well-formed target node, an absent key, and an unused non-nil pointer} FASTInsert {returns true exactly when there is room, adding the pair in unsigned key order} *)
  insert_step addr key ptr before true after <->
  state_wf before /\ addr = before.(node_addr) /\ search_spec before.(node_valid_pairs) key = None /\
  ptr <> null /\ ~ In ptr (map snd before.(node_valid_pairs)) /\
  (length before.(node_valid_pairs) < before.(node_capacity))%nat /\
  after = node_state_with_valid_pair_values before (insert_spec before.(node_valid_pairs) key ptr).
Proof.
  unfold insert_step. destruct (Nat.ltb_spec0 (length before.(node_valid_pairs)) before.(node_capacity)). (* destruct with Nat.ltb_spec0 separates the branch with spare capacity from the full-node branch *)
  all: intuition congruence.
Qed.

Lemma insert_step_full_iff addr key ptr before after : (* {a well-formed target node, an absent key, and an unused non-nil pointer} FASTInsert {returns false exactly when the node is full, with the node unchanged} *)
  insert_step addr key ptr before false after <->
  state_wf before /\ addr = before.(node_addr) /\ search_spec before.(node_valid_pairs) key = None /\
  ptr <> null /\ ~ In ptr (map snd before.(node_valid_pairs)) /\
  length before.(node_valid_pairs) = before.(node_capacity) /\ after = before.
Proof.
  unfold insert_step. destruct (Nat.ltb_spec0 (length before.(node_valid_pairs)) before.(node_capacity)).
  - intuition (congruence || lia).
  - assert (state_wf before -> (length before.(node_valid_pairs) <= before.(node_capacity))%nat) as Hbound. (* assert records the capacity bound that is needed to show the node is exactly full *)
    { intros (_ & _ & Hlen & _). exact Hlen. }
    intuition (congruence || lia). (* intuition and lia combine the capacity bound with the full-branch test to force equality and no update *)
Qed.

Local Lemma search_spec_first_pair first_key first_ptr rest key : (* {a list with a first pair and a query key} search_spec {returns the first pointer if its key matches, otherwise searches the tail} *)
  search_spec ((first_key, first_ptr) :: rest) key =
    if bool_decide (first_key = key) then Some first_ptr else search_spec rest key.
Proof.
  unfold search_spec. cbn [List.find fst]. case_bool_decide; reflexivity.
Qed.

Local Lemma insert_spec_pairs pairs key ptr : (* {any list of pairs and a pair to insert} insert_spec {returns a permutation of the original list with one occurrence of the supplied pair added} *)
  Permutation ((key, ptr) :: pairs) (insert_spec pairs key ptr).
Proof.
  induction pairs as [|entry rest IH]; cbn [insert_spec]; first reflexivity.
  destruct (Z.ltb (uint.Z key) (uint.Z (fst entry))); first reflexivity.
  etransitivity; [apply perm_swap | now apply perm_skip]. (* etransitivity composes perm_swap at the head with perm_skip applied to the tail permutation *)
Qed.

Local Lemma insert_spec_preserves_key_order pairs key ptr : (* {strictly increasing unsigned keys and an inserted key absent from the list} insert_spec {the updated keys are strictly increasing in unsigned order} *)
  let keys := map (fun entry : w64 * loc => uint.Z (fst entry)) in
  search_spec pairs key = None -> StronglySorted Z.lt (keys pairs) ->
  StronglySorted Z.lt (keys (insert_spec pairs key ptr)).
Proof.
  cbv zeta. induction pairs as [|[first_key first_ptr] rest IH]; intros Hfresh Hsorted.
  - repeat constructor.
  - apply StronglySorted_inv in Hsorted as [Hrest Hgreater].
    rewrite search_spec_first_pair in Hfresh. case_bool_decide as Hdistinct; first discriminate. (* rewrite exposes the first-pair lookup, and case_bool_decide uses freshness to reject an equal key *)
    cbn [insert_spec fst]. destruct (Z.ltb_spec (uint.Z key) (uint.Z first_key)) as [Hlt | Hge].
    + constructor; first (constructor; assumption).
      constructor; first exact Hlt. eapply Forall_impl; [exact Hgreater | ]. (* eapply with Forall_impl extends the bound from the old first key to the smaller inserted key *)
      intros later Hlater. exact (Z.lt_trans _ _ _ Hlt Hlater).
    + assert (Hlt : (uint.Z first_key < uint.Z key)%Z).
      { assert (uint.Z first_key <> uint.Z key) by (intro H; apply Hdistinct; now apply word.unsigned_inj). lia. } (* word.unsigned_inj turns equal unsigned values into equal keys, and lia combines distinctness with the ordering test *)
      constructor; first exact (IH Hfresh Hrest).
      pose proof (Permutation_map (fun e : w64 * loc => uint.Z (fst e)) (insert_spec_pairs rest key ptr)) as Hkeys. (* pose proof with Permutation_map identifies the unsigned keys of the new tail up to permutation *)
      eapply Permutation_Forall; [exact Hkeys | ]. constructor; assumption. (* eapply with Permutation_Forall transfers the old head’s strict lower bound to every key in the updated tail *)
Qed.

Lemma insert_step_preserves_state_wf addr key ptr before result after : (* {a legal abstract insert step} insert_step {the ending node state is well-formed} *)
  insert_step addr key ptr before result after -> state_wf after.
Proof.
  intros Hstep. destruct result.
  + apply insert_step_success_iff in Hstep as (Hwf & _ & Hfresh & Hptr & Hunused & Hroom & ->). (* apply with insert_step_success_iff obtains freshness, spare capacity, and the exact updated node *)
    destruct Hwf as (Haddr & Hcap & _ & Horder & Hnonnull & Hunique).
    pose proof (insert_spec_pairs before.(node_valid_pairs) key ptr) as Hpairs.
    pose proof (Permutation_map snd Hpairs) as Hptrs. (* pose proof with Permutation_map projects the pair permutation to the pointer list *)
    unfold state_wf. cbn [node_state_with_valid_pair_values node_addr node_capacity node_valid_pairs].
    split; first exact Haddr. split; first exact Hcap.
    split; first (rewrite <- (Permutation_length Hpairs); cbn [length]; lia). (* rewrite uses Permutation_length to count the added pair, and lia uses spare capacity *)
    split; first exact (insert_spec_preserves_key_order _ _ _ Hfresh Horder).
    split.
    * intros Hin. apply (Permutation_in _ (Permutation_sym Hptrs)) in Hin. cbn [map snd In] in Hin. tauto. (* apply with Permutation_in traces a hypothetical nil pointer to the old list or the new pointer *)
    * rewrite <- Hptrs. constructor; last exact Hunique. now rewrite list_elem_of_In. (* rewrite transports distinctness along the permutation, and constructor checks freshness of the new pointer *)
  + apply insert_step_full_iff in Hstep as (Hwf & _ & _ & _ & _ & _ & ->). exact Hwf.
Qed.

Lemma valid_pairs_empty left_ptr : valid_pairs left_ptr nil = nil. (* {an empty record list and any left pointer} valid_pairs {returns an empty list of pairs} *)
Proof. reflexivity. Qed.

Lemma valid_pairs_nil_right_pointer left_ptr record rest : (* {the current record has a nil right pointer} valid_pairs {stops at that record and returns an empty list of pairs} *)
  record.(fast.Record.Ptr') = null ->
  valid_pairs left_ptr (record :: rest) = nil.
Proof.
  intros Hnil. cbn [valid_pairs]. case_decide; congruence.
Qed.

Corollary valid_pairs_both_pointers_nil_stops key rest : (* {the current record has nil left and right pointers} valid_pairs {stops at that record and returns an empty list of pairs} *)
  valid_pairs null (fast.Record.mk key null :: rest) = nil.
Proof. apply valid_pairs_nil_right_pointer. reflexivity. Qed.

Lemma valid_pairs_equal_pointers left_ptr record rest : (* {the current record has equal non-nil left and right pointers} valid_pairs {skips this record and decodes the tail starting from its right pointer} *)
  record.(fast.Record.Ptr') <> null ->
  left_ptr = record.(fast.Record.Ptr') ->
  valid_pairs left_ptr (record :: rest) = valid_pairs record.(fast.Record.Ptr') rest.
Proof.
  intros Hnonnull Hequal. cbn [valid_pairs]. repeat case_decide; congruence. (* cbn exposes both pointer tests, and case_decide with congruence selects the masked-key branch *)
Qed.

Lemma valid_pairs_different_pointers left_ptr record rest : (* {the current right pointer is non-nil and differs from the left pointer} valid_pairs {keeps the current key and right pointer, followed by the tail decoded from that right pointer} *)
  record.(fast.Record.Ptr') <> null ->
  left_ptr <> record.(fast.Record.Ptr') ->
  valid_pairs left_ptr (record :: rest) =
    (record.(fast.Record.Key'), record.(fast.Record.Ptr')) :: valid_pairs record.(fast.Record.Ptr') rest.
Proof.
  intros Hnonnull Hdifferent. cbn [valid_pairs]. repeat case_decide; congruence.
Qed.

(** the entry conditions in [WriteDurability.v] connect the Goose heap to a clean image with matching slice
    bounds and count. The leftmost marker is non-nil, differs from the inserted pointer, and remains fixed.
    The abstract insert rule fixes the old and new states. The proof in [WriteDurability.v] relates each generated
    store to its modeled image update, and [FASTInsert_reachable_prefix] guarantees a recoverable image of one
    of those two states at every reachable prefix under its assumptions *)
