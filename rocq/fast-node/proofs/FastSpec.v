(** in MailAPI, [MailAPI.v] defines the abstract mail service. [MailAPILemmas.v] proves facts about its operation rules.
    FastSpec: a shared specification describing one FAST node by defining the key-pointer pairs its records represent, what a search returns,
    and how an insert or delete should change those contents *)

From Perennial.goose_lang Require Import locations. (* use Goose heap addresses and the nil location *)
From Perennial.Helpers Require Import Integers. (* use fixed-width words and their signed and unsigned integer interpretations *)

(** in MailAPI, [Mail.Op] gives each operation a result type. For example, [Pickup_End] returns a Goose slice of messages and [Delete] returns unit.
    FastSpec: [Op R] describes a call whose result has type [R]. In the single-node spec, [node_addr] identifies the node under discussion.
    - LockFreeSearch returns [(ptr, sibling_node_addr)] in Go return order. On an isolated node, a hit is [(ptr, null)] and a miss is [(null, null)].
    - FASTInsert takes the key and pointer of a key-pointer pair and returns a boolean.
    - FASTDelete takes a key and returns a boolean.
    The API uses the Goose key and pointer types. The generated Node and Record declarations describe the implementation layout. NewNode
    establishes the initial state *)
Inductive Op : Type -> Type := (* define the operations of an isolated FAST node and the return type of each *)
| LockFreeSearch (node_addr : loc) (key : w64) : Op (loc * loc)%type
| FASTInsert (node_addr : loc) (key : w64) (ptr : loc) : Op bool
| FASTDelete (node_addr : loc) (key : w64) : Op bool.

(** in MailAPI, [Mail.State] holds a heap, a library-wide open flag, and a map from user IDs to mailbox statuses and message maps.
    FastSpec: The abstract state records the node address, its fixed capacity, and its valid key-pointer pairs in strictly increasing key order.
    A key-pointer pair records the pointer associated with the key. The caller retains ownership of the pointed-to byte. The node operations only compare and
    copy the pointer.
    The single-node contracts take SiblingPtr to be nil. They cover populated nodes as well as the empty node. The new Go constructor reserves a non-nil leftmost marker. The decoder also accepts older
    images with a nil LeftmostPtr *)
From stdpp Require Import sorting. (* use sorted-list definitions and lemmas for the key order proofs *)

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

(** in MailAPI, [createMessages] turns an abstract mailbox snapshot into the message records returned to the caller. The connection between concrete
    files and abstract mail belongs to [InboxInv] in [MailTriples.v].
    FastSpec: The shared decoder starts with the leftmost pointer and reads the records in order up to the first nil right pointer.
    Before that sentinel, a slot contributes its key and right pointer exactly when its left and right pointers differ.
    For example, with a nil leftmost pointer and distinct non-null pA and pB, [(10,pA) (25,pA) (40,pB) (_,nil)] decodes to [(10,pA) (40,pB)].
    The two copies of pA surround key 25. [recoverable_node_image] allows this interrupted shift even when Cnt is stale. In [clean_node_image],
    Cnt agrees with the number of valid pairs and the sentinel immediately follows them *)
From Demo Require Import fast_bugfree. (* imports the Node and Record types generated from fast_bugfree.go *)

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

(** [phys_records] contains the slots of the Go Records slice at the node address in [s]. The heap proof supplies those records.
    Decoding is total on lists. A recoverable image additionally requires an actual sentinel, even when the node is full *)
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

(** in MailAPI, [Mail.step] gives the allowed effect of a call. For example, [Delete] on an open library requires a locked mailbox and an existing
    message ID. Its step removes that message.
    FastSpec: Each operation rule specifies the result and its effect on [node_valid_pairs].
    - LockFreeSearch preserves [node_valid_pairs]. It returns the pointer paired with the key, or a miss if the key is absent.
    - FASTInsert requires a fresh key and a fresh non-null pointer. With room, it adds the pair in unsigned key order and returns true. At capacity it
      returns false and preserves the state.
    - FASTDelete removes the requested pair and returns true if present. An absent key gives false and preserves the state.
    The paper describes inserts, deletes, and searches in terms of key-pointer pairs (FAST '18, sections 3 and 5).
    The full-node false result is the Go single-node API's choice. The Rust writers also check for an exhausted epoch, and Rust insert returns false
    for duplicate keys and invalid pointers. Here freshness is a caller precondition *)
Definition search_spec (pairs : list (w64 * loc)) (key : w64) : option loc := (* search for one key (w64) in the valid pairs and return its pointer, if present (option loc) *)
  option_map snd (List.find (fun entry => bool_decide (fst entry = key)) pairs).

Fixpoint insert_spec (pairs : list (w64 * loc)) (key : w64) (ptr : loc) : list (w64 * loc) := (* given a fresh key and pointer, form the new list of valid pairs in key order *)
  match pairs with
  | nil => (key, ptr) :: nil
  | entry :: rest =>
      if Z.ltb (uint.Z key) (uint.Z (fst entry)) then (key, ptr) :: pairs
      else entry :: insert_spec rest key ptr
  end.

Fixpoint delete_spec (pairs : list (w64 * loc)) (key : w64) : list (w64 * loc) := (* given a key (w64), form the list of valid pairs remaining after deletion *)
  match pairs with
  | nil => nil
  | entry :: rest =>
      let tail := delete_spec rest key in
      if bool_decide (fst entry = key) then tail
      else entry :: tail
  end.

Definition node_state_with_valid_pair_values (s : State) (pairs : list (w64 * loc)) : State := (* return a new State with the supplied pairs, keeping the node address and capacity *)
  {| node_addr := s.(node_addr); node_capacity := s.(node_capacity); node_valid_pairs := pairs |}.

Definition step {R : Type} (op : Op R) (before : State) (result : R) (after : State) : Prop := (* specify each ordinary call’s allowed inputs, return value, and effect on the abstract node *)
  state_wf before /\
  let pairs := before.(node_valid_pairs) in
  match op in Op T return T -> Prop with
  | LockFreeSearch addr key => fun answer =>
      addr = before.(node_addr) /\ after = before /\
      answer = (match search_spec pairs key with Some ptr => ptr | None => null end, null)
  | FASTInsert addr key ptr => fun ok =>
      addr = before.(node_addr) /\ search_spec pairs key = None /\
      ptr <> null /\ ~ In ptr (map snd pairs) /\
      if Nat.ltb (length pairs) before.(node_capacity) then
        ok = true /\ after = node_state_with_valid_pair_values before (insert_spec pairs key ptr)
      else ok = false /\ after = before
  | FASTDelete addr key => fun deleted =>
      addr = before.(node_addr) /\
      match search_spec pairs key with
      | Some _ => deleted = true /\ after = node_state_with_valid_pair_values before (delete_spec pairs key)
      | None => deleted = false /\ after = before
      end
  end result.

(** in MailAPI, [Pickup_Start] selects a snapshot. A delivery may add a message before [Pickup_End] returns the earlier snapshot.
    FastSpec: At one node state, a hit returning [p] means [(key, p)] belongs to [node_valid_pairs], and a miss means the key is absent.
    The interference model and the during-call search guarantee live in [Concurrency.v], along with the proofs for reader loads and writer shifts *)

(** in MailAPI, [crash_step] closes the library and clears the heap. The mailbox contents survive. [finish_step] has the same effect at the end of a run.
    FastSpec: The update rule determines the old and new logical contents, and the decoder relates an image to its valid pairs.
    A normal return leaves the node available for another call. The crash model in [Durability.v] describes which images can survive a store or flush.
    Its durability condition allows the complete old or new contents during an update and requires the new contents after success until the next update.
    The current Go flush helper has an empty body. [Concurrency.v] describes search after restart under its interference assumptions *)

(** in MailAPI, [Open], [Lock], and [Unlock] are client operations. Pickup and delivery each wrap two abstract steps. Helpers allocate the pickup result
    slice and track read access to the delivery input. [DataOp] specifies which client heap operations are allowed.
    FastSpec: The client passes a key or pointer and receives a pointer or boolean. The writer takes the mutex internally.
    The model of writer serialization and reader observations between loads lives in [Concurrency.v].
    The persistence model for stores under that same mutex lives in [Durability.v] *)

(** in MailAPI, [Mail.initP] starts with an empty heap, a closed library, and empty, unlocked mailboxes for user IDs 0 through 99.
    FastSpec: [initP] describes the node when [NewNode] returns. It has the returned address, the requested capacity, and an empty sequence of valid
    key-pointer pairs. [clean_node_image] connects the allocated records to this state. Its zero count and nil right pointer in the first slot
    agree with an empty sequence *)
Definition initP (returned_addr : loc) (requested_capacity : w64) (s : State) : Prop := (* require the returned address and requested capacity to describe a well-formed node with no valid pairs *)
  state_wf s /\
  s.(node_addr) = returned_addr /\
  Z.of_nat s.(node_capacity) = sint.Z requested_capacity /\
  s.(node_valid_pairs) = nil.

(** in MailAPI, [sem] groups ordinary, crash, and finish transitions. The [crash_step_val] and [finish_step_val] lemmas show those transitions have an
    outcome. Their [non_err] lemmas rule out errors. [Mail.l] packages the semantics, initial-state predicate, and trace projection.
    FastSpec: A combined refinement requires a Perennial interface for the abstract FAST rules and the corresponding layer obligations.
    The persistent-image obligation for the Go stores lives in [Durability.v] *)

(** in the MailAPILemmas example, [delete_step_inv] derives the facts needed for a pending delete. [deliver_start_step_inv_do] takes the abstract delivery-start step
    and provides the updated abstract state.
    FastSpec: Each equivalence below can be read in two directions. A legal operation step determines facts about its result and the node's valid pairs.
    Those facts also justify the corresponding abstract step. Both directions for search concern one state.
    The guarantee that the state occurred during the search lives in [Concurrency.v]. The operation proofs use the search lemmas below *)
Lemma search_spec_some_iff pairs key ptr : (* {pairs have strictly increasing unsigned keys} search_spec {returns a given pointer exactly when the queried key and that pointer form a pair in the list} *)
  StronglySorted Z.lt (map (fun entry => uint.Z (fst entry)) pairs) ->
  (search_spec pairs key = Some ptr <-> In (key, ptr) pairs).
Proof.
  induction pairs as [|[first_key first_ptr] rest IH]; intros Hsorted.
  - cbn [search_spec List.find option_map In]. intuition discriminate.
  - apply StronglySorted_inv in Hsorted as [Hrest Hgreater]. (* apply with StronglySorted_inv exposes the sorted tail and the strict lower bound on its keys *)
    unfold search_spec. cbn [List.find fst]. case_bool_decide as Hkey.
    + subst first_key. cbn [option_map snd In]. split.
      * intros Heq. inversion Heq. now left.
      * intros [Heq | Hin]; first congruence.
        apply (in_map (fun entry : w64 * loc => uint.Z (fst entry))) in Hin.
        rewrite List.Forall_forall in Hgreater. exfalso. exact (Z.lt_irrefl _ (Hgreater _ Hin)). (* rewrite exposes the pointwise key bound, and exfalso rules out a key smaller than itself *)
    + fold (search_spec rest key). rewrite (IH Hrest). cbn [In]. intuition congruence. (* fold exposes the recursive search, and rewrite uses the induction hypothesis for the sorted tail *)
Qed.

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

Lemma search_step_hit_iff addr key ptr before after : (* {the address names a well-formed node and the candidate pointer is non-nil} LockFreeSearch {returns that pointer and a nil sibling exactly when the matching pair is present, with the node unchanged} *)
  ptr <> null ->
  (step (LockFreeSearch addr key) before (ptr, null) after <->
   state_wf before /\ addr = before.(node_addr) /\ after = before /\
   In (key, ptr) before.(node_valid_pairs)).
Proof.
  intros Hnonnull. unfold step. split.
  - intros (Hwf & Haddr & Hafter & Hanswer). refine (conj Hwf (conj Haddr (conj Hafter _))).
    destruct Hwf as (_ & _ & _ & Hsorted & _).
    apply (proj1 (search_spec_some_iff _ _ _ Hsorted)). (* apply uses the forward direction of search_spec_some_iff to turn the lookup result into pair membership *)
    destruct (search_spec _ key); congruence. (* destruct splits lookup into hit and miss, and congruence uses the non-nil result to rule out a miss *)
  - intros (Hwf & Haddr & Hafter & Hin). split; first exact Hwf.
    destruct Hwf as (_ & _ & _ & Hsorted & _).
    rewrite (proj2 (search_spec_some_iff _ _ _ Hsorted) Hin). auto. (* rewrite uses the reverse direction of search_spec_some_iff to obtain the exact returned pointer *)
Qed.

Lemma search_step_miss_iff addr key before after : (* {the address names a well-formed node} LockFreeSearch {returns two nil pointers exactly when the key is absent, with the node unchanged} *)
  step (LockFreeSearch addr key) before (null, null) after <->
  state_wf before /\ addr = before.(node_addr) /\ after = before /\
  (forall ptr, ~ In (key, ptr) before.(node_valid_pairs)).
Proof.
  unfold step. rewrite <- search_spec_none_iff. split. (* rewrite with search_spec_none_iff turns key absence into a lookup miss, and split proves both directions *)
  - intros (Hwf & Haddr & Hafter & Hanswer). split; first exact Hwf.
    split; first exact Haddr. split; first exact Hafter.
    destruct (search_spec _ key) as [ptr|] eqn:Hsearch; last reflexivity.
    destruct Hwf as (_ & _ & _ & Hsorted & Hnonnull & _).
    apply (proj1 (search_spec_some_iff _ _ _ Hsorted)) in Hsearch.
    inversion Hanswer; subst. exfalso. apply Hnonnull. exact (in_map snd _ _ Hsearch). (* inversion identifies the hypothetical pointer with nil, and exfalso uses well-formedness to rule it out *)
  - intros (Hwf & Haddr & Hafter & Hsearch). rewrite Hsearch. auto.
Qed.

Lemma insert_step_success_iff addr key ptr before after : (* {a well-formed target node, an absent key, and an unused non-nil pointer} FASTInsert {returns true exactly when there is room, adding the pair in unsigned key order} *)
  step (FASTInsert addr key ptr) before true after <->
  state_wf before /\ addr = before.(node_addr) /\ search_spec before.(node_valid_pairs) key = None /\
  ptr <> null /\ ~ In ptr (map snd before.(node_valid_pairs)) /\
  (length before.(node_valid_pairs) < before.(node_capacity))%nat /\
  after = node_state_with_valid_pair_values before (insert_spec before.(node_valid_pairs) key ptr).
Proof.
  unfold step. destruct (Nat.ltb_spec0 (length before.(node_valid_pairs)) before.(node_capacity)). (* destruct with Nat.ltb_spec0 separates the branch with spare capacity from the full-node branch *)
  all: intuition congruence.
Qed.

Lemma insert_step_full_iff addr key ptr before after : (* {a well-formed target node, an absent key, and an unused non-nil pointer} FASTInsert {returns false exactly when the node is full, with the node unchanged} *)
  step (FASTInsert addr key ptr) before false after <->
  state_wf before /\ addr = before.(node_addr) /\ search_spec before.(node_valid_pairs) key = None /\
  ptr <> null /\ ~ In ptr (map snd before.(node_valid_pairs)) /\
  length before.(node_valid_pairs) = before.(node_capacity) /\ after = before.
Proof.
  unfold step. destruct (Nat.ltb_spec0 (length before.(node_valid_pairs)) before.(node_capacity)).
  - intuition (congruence || lia).
  - assert (state_wf before -> (length before.(node_valid_pairs) <= before.(node_capacity))%nat) as Hbound. (* assert records the capacity bound that is needed to show the node is exactly full *)
    { intros (_ & _ & Hlen & _). exact Hlen. }
    intuition (congruence || lia). (* intuition and lia combine the capacity bound with the full-branch test to force equality and no update *)
Qed.

Lemma delete_step_success_iff addr key before after : (* {the address names a well-formed node} FASTDelete {returns true exactly when the requested key is present, removing its pair} *)
  step (FASTDelete addr key) before true after <->
  state_wf before /\ addr = before.(node_addr) /\ (exists ptr, In (key, ptr) before.(node_valid_pairs)) /\
  after = node_state_with_valid_pair_values before (delete_spec before.(node_valid_pairs) key).
Proof.
  unfold step. split.
  - intros (Hwf & Haddr & Hresult). split; first exact Hwf. split; first exact Haddr.
    destruct (search_spec _ key) as [ptr|] eqn:Hsearch; last intuition discriminate.
    destruct Hwf as (_ & _ & _ & Hsorted & _). split; last tauto.
    exists ptr. exact (proj1 (search_spec_some_iff _ _ _ Hsorted) Hsearch). (* exists takes the pointer returned by lookup, and exact uses search_spec_some_iff to show membership *)
  - intros (Hwf & Haddr & [ptr Hin] & Hafter). split; first exact Hwf.
    destruct Hwf as (_ & _ & _ & Hsorted & _).
    rewrite (proj2 (search_spec_some_iff _ _ _ Hsorted) Hin). auto. (* rewrite recovers the successful lookup from membership, selecting the branch that removes the pair *)
Qed.

Lemma delete_step_missing_iff addr key before after : (* {the address names a well-formed node} FASTDelete {returns false exactly when the requested key is absent, with the node unchanged} *)
  step (FASTDelete addr key) before false after <->
  state_wf before /\ addr = before.(node_addr) /\
  (forall ptr, ~ In (key, ptr) before.(node_valid_pairs)) /\ after = before.
Proof.
  unfold step. rewrite <- search_spec_none_iff. destruct (search_spec _ key); intuition congruence. (* rewrite translates key absence to None, and destruct distinguishes the two lookup results of the delete rule *)
Qed.

(** in the MailAPILemmas example, the mailbox contents form a finite map. For example, [delete_step_inv] establishes that looking up the requested ID yields a
    message body.
    FastSpec: Searching an empty sequence gives a miss. Within a well-formed node, each valid key has a unique pointer. An insert or delete that returns true changes
    the search result only for its own key. An insert or delete that returns false preserves the search result for every key *)
Lemma search_spec_empty key : search_spec nil key = None. (* {an empty list of pairs and any query key} search_spec {returns None} *)
Proof. reflexivity. Qed.

Lemma valid_pair_pointer_unique s key ptr1 ptr2 : (* {a well-formed node contains two pairs with the same key} valid-pair membership {the two pointers are equal} *)
  state_wf s -> In (key, ptr1) s.(node_valid_pairs) -> In (key, ptr2) s.(node_valid_pairs) -> ptr1 = ptr2.
Proof.
  intros (_ & _ & _ & Hsorted & _) Hin1 Hin2.
  apply (proj2 (search_spec_some_iff _ _ _ Hsorted)) in Hin1, Hin2. (* apply with search_spec_some_iff turns both memberships into lookup results for the same key *)
  congruence.
Qed.

Local Lemma search_spec_first_pair first_key first_ptr rest key : (* {a list with a first pair and a query key} search_spec {returns the first pointer if its key matches, otherwise searches the tail} *)
  search_spec ((first_key, first_ptr) :: rest) key =
    if bool_decide (first_key = key) then Some first_ptr else search_spec rest key.
Proof.
  unfold search_spec. cbn [List.find fst]. case_bool_decide; reflexivity.
Qed.

Lemma search_spec_after_insert pairs key ptr search_key : (* {the inserted key is absent from the original list} search_spec after insert_spec {finds the inserted pointer for that key and preserves all other lookup results} *)
  search_spec pairs key = None ->
  search_spec (insert_spec pairs key ptr) search_key =
    if bool_decide (key = search_key) then Some ptr else search_spec pairs search_key.
Proof.
  induction pairs as [|[first_key first_ptr] rest IH]; intros Hfresh.
  - cbn [insert_spec]. apply search_spec_first_pair.
  - cbn [insert_spec fst]. destruct (Z.ltb (uint.Z key) (uint.Z first_key)).
    + apply search_spec_first_pair.
    + rewrite search_spec_first_pair in Hfresh. case_bool_decide as Hfirst; first discriminate. (* rewrite exposes the old first key, and case_bool_decide uses freshness to rule out a match there *)
      rewrite !search_spec_first_pair (IH Hfresh). (* rewrite with IH applies the insertion equation to the tail, where the inserted key is absent *)
      repeat case_bool_decide; congruence.
Qed.

Lemma search_spec_after_delete pairs key search_key : (* {any list of pairs and a key to delete} search_spec after delete_spec {misses the deleted key and preserves all other lookup results} *)
  search_spec (delete_spec pairs key) search_key =
    if bool_decide (key = search_key) then None else search_spec pairs search_key.
Proof.
  induction pairs as [|[first_key first_ptr] rest IH].
  - cbn [delete_spec]. rewrite search_spec_empty. case_bool_decide; reflexivity.
  - cbn [delete_spec fst]. destruct (bool_decide (first_key = key)) eqn:Hfirst.
    + apply bool_decide_eq_true_1 in Hfirst. subst first_key.
      rewrite IH search_spec_first_pair. case_bool_decide; reflexivity. (* rewrite uses IH for the tail search and the first-pair rule to preserve lookups for keys other than the deleted one *)
    + apply bool_decide_eq_false_1 in Hfirst. rewrite !search_spec_first_pair IH. (* apply extracts key inequality, and rewrite uses IH for deletion behind the retained first pair *)
      repeat case_bool_decide; congruence.
Qed.

Lemma search_after_insert_returns_true addr key ptr before after search_key : (* {a legal FASTInsert step returns true} search_spec on the ending state {finds the inserted pointer for the inserted key and preserves all other lookup results} *)
  step (FASTInsert addr key ptr) before true after ->
  search_spec after.(node_valid_pairs) search_key =
    if bool_decide (key = search_key) then Some ptr else search_spec before.(node_valid_pairs) search_key.
Proof.
  intros Hstep. apply insert_step_success_iff in Hstep as (_ & _ & Hfresh & _ & _ & _ & ->). (* apply extracts the freshness condition and substitutes the list fixed by the successful insert step *)
  exact (search_spec_after_insert _ _ _ _ Hfresh).
Qed.

Lemma search_after_delete_returns_true addr key before after search_key : (* {a legal FASTDelete step returns true} search_spec on the ending state {misses the deleted key and preserves all other lookup results} *)
  step (FASTDelete addr key) before true after ->
  search_spec after.(node_valid_pairs) search_key =
    if bool_decide (key = search_key) then None else search_spec before.(node_valid_pairs) search_key.
Proof.
  intros Hstep. apply delete_step_success_iff in Hstep as (_ & _ & _ & ->).
  apply search_spec_after_delete.
Qed.

Lemma search_after_insert_returns_false addr key ptr before after search_key : (* {a legal FASTInsert step returns false} search_spec on the ending state {returns the same result as on the starting state for every key} *)
  step (FASTInsert addr key ptr) before false after ->
  search_spec after.(node_valid_pairs) search_key = search_spec before.(node_valid_pairs) search_key.
Proof.
  intros Hstep. apply insert_step_full_iff in Hstep as (_ & _ & _ & _ & _ & _ & ->). reflexivity.
Qed.

Lemma search_after_delete_returns_false addr key before after search_key : (* {a legal FASTDelete step returns false} search_spec on the ending state {returns the same result as on the starting state for every key} *)
  step (FASTDelete addr key) before false after ->
  search_spec after.(node_valid_pairs) search_key = search_spec before.(node_valid_pairs) search_key.
Proof.
  intros Hstep. apply delete_step_missing_iff in Hstep as (_ & _ & _ & ->). reflexivity.
Qed.

(** in the MailAPILemmas example, Mailboat uses operation rules to derive facts about the abstract mailbox state.
    FastSpec: The ending state of each ordinary step must meet the starting-state conditions for the next call. The list facts below handle the
    two operations that change the valid pairs *)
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

Local Lemma delete_spec_sublist pairs key : (* {any list of pairs and a key to remove} delete_spec {returns a subsequence of the original list in the same relative order} *)
  sublist (delete_spec pairs key) pairs.
Proof.
  induction pairs as [|entry rest IH]; cbn [delete_spec]; first constructor.
  case_bool_decide; [apply sublist_cons | apply sublist_skip]; exact IH. (* case_bool_decide chooses the sublist rule for dropping a matching head or retaining a different one *)
Qed.

Local Lemma sublist_preserves_key_order (kept original : list Z) : (* {the original keys are strictly increasing and the kept keys are a subsequence} sublist {the kept keys are also strictly increasing} *)
  sublist kept original -> StronglySorted Z.lt original -> StronglySorted Z.lt kept.
Proof.
  intros Hsub. induction Hsub as [|key kept original Hsub IH|key kept original Hsub IH]; intros Hsorted. (* induction follows the sublist constructors for the empty, keep-head, and drop-head cases *)
  - constructor.
  - apply StronglySorted_inv in Hsorted as [Htail Hgreater]. constructor; first exact (IH Htail).
    apply Forall_forall. rewrite Forall_forall in Hgreater. intros later Hin. apply Hgreater.
    exact (sublist_subseteq _ _ Hsub later Hin). (* exact uses sublist_subseteq to show that a retained tail key was present in the original tail *)
  - apply StronglySorted_inv in Hsorted as [Htail _]. exact (IH Htail).
Qed.

Lemma step_preserves_state_wf {R} (op : Op R) before result after : (* {a legal abstract operation step} step {the ending node state is well-formed} *)
  step op before result after -> state_wf after.
Proof.
  destruct op as [addr key | addr key ptr | addr key]; intros Hstep.
  - destruct Hstep as (Hwf & _ & -> & _). exact Hwf.
  - destruct result.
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
  - destruct result.
    + apply delete_step_success_iff in Hstep as (Hwf & _ & _ & ->).
      destruct Hwf as (Haddr & Hcap & Hlen & Horder & Hnonnull & Hunique).
      pose proof (delete_spec_sublist before.(node_valid_pairs) key) as Hsub. (* pose proof with delete_spec_sublist shows that deletion retains a subsequence of the original pairs *)
      pose proof (fmap_sublist snd _ _ Hsub) as Hptrs.
      unfold state_wf. cbn [node_state_with_valid_pair_values node_addr node_capacity node_valid_pairs].
      split; first exact Haddr. split; first exact Hcap.
      split; first (eapply Nat.le_trans; [apply (sublist_length _ _ Hsub) | exact Hlen]).
      split; first (eapply sublist_preserves_key_order; [apply fmap_sublist; exact Hsub | exact Horder]). (* eapply with sublist_preserves_key_order transports strict ordering to the retained unsigned keys *)
      split; last exact (sublist_NoDup _ _ Hunique Hptrs).
      rewrite <- list_elem_of_In in Hnonnull. rewrite <- list_elem_of_In. intros Hin. apply Hnonnull.
      exact (sublist_subseteq _ _ Hptrs null Hin). (* exact uses sublist_subseteq to carry any hypothetical nil pointer back to the original pointer list *)
    + apply delete_step_missing_iff in Hstep as (Hwf & _ & _ & ->). exact Hwf.
Qed.

(** in the MailAPILemmas example, [MailAPILemmas.v] reasons about abstract mailbox and heap operations. Mailboat uses [InboxInv] in [MailTriples.v] when it needs to
    relate an on-disk message to an entry in the abstract map.
    FastSpec: FAST ’18 §3 uses a nil right pointer as the sentinel and ignores a key between equal pointers. In Verus, [durability.rs] defines [view]
    with both rules. [shift.rs] defines [visible] on the prefix supplied to it. Here [valid_pairs] reads the left pointer and the generated Record fields
    from one image. When two images decode to equal pairs, [search_same_valid_pairs] gives equal search results *)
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

Lemma search_same_valid_pairs left1 records1 left2 records2 key : (* {two physical images decode to the same valid pairs} search_spec {returns the same result for either image for any query key} *)
  valid_pairs left1 records1 = valid_pairs left2 records2 ->
  search_spec (valid_pairs left1 records1) key = search_spec (valid_pairs left2 records2) key.
Proof. intros Hsame. now rewrite Hsame. Qed.

(** in the MailAPILemmas example, one group of lemmas reasons about opening the service and mailbox lock status. Another covers client heap loads and stores, slice
    append, byte-to-string conversion, and lock acquire/release. Auxiliary tactics rule out abstract error cases for well-behaved clients. Typeclass
    instances supply default state and lock values.
    FastSpec: The operation-result, search, and decoding lemmas in [FastSpec.v] supply shared facts about the abstract node and its valid pairs.
    Lemmas about what survives a crash live in [Durability.v]. Lemmas about what a reader can observe during a writer's update
    live in [Concurrency.v] *)
