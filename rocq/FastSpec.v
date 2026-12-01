(** MailAPI: [MailAPI.v] defines the abstract mail service. [MailAPILemmas.v] proves facts about its operation rules.

    FastSpec: The planned shared specification describes one FAST node by defining the key-pointer pairs its records represent, what a search returns,
    and how an insert or delete should change those contents. *)

(* ====================================================================== *)
(** * Part I — Abstract API and state machine *)
(* ====================================================================== *)

(** ** Operations and result types *)

From Perennial.goose_lang Require Import locations.
From Perennial.Helpers Require Import Integers.

(** MailAPI: [Mail.Op] gives each operation a result type. For example, [Pickup_End] returns a Goose slice of messages and [Delete] returns unit.

    FastSpec: [Op R] describes a call whose result has type [R]. In the single-node spec, [node_addr] identifies the node under discussion.

    - Search returns [(ptr, sibling_node_addr)] in Go return order. On an isolated node, a hit is [(ptr, null)] and a miss is [(null, null)].
    - Insert takes the key and pointer of a key-pointer pair and returns a boolean.
    - Delete takes a key and returns a boolean.

    Use the Goose key and pointer types at the API boundary. The generated Node and Record declarations describe the implementation layout. NewNode
    establishes the initial state. FASTRecover is an internal helper called under the writer lock by FASTInsert and FASTDelete. *)

Inductive Op : Type -> Type :=
| LockFreeSearch (node_addr : loc) (key : w64) : Op (loc * loc)%type (* node address (loc), search key (w64) → pointer for the key (loc), sibling pointer (loc) *)
| FASTInsert (node_addr : loc) (key : w64) (ptr : loc) : Op bool     (* node address (loc), key (w64), pointer (loc) → whether inserted (bool) *)
| FASTDelete (node_addr : loc) (key : w64) : Op bool.                (* node address (loc), key (w64) → whether deleted (bool) *)
(* Note that FASTRecover is an internal helper called under the writer lock by FASTInsert and FASTDelete. *)

(** ** Abstract state and scope *)

(** MailAPI: [Mail.State] holds a heap, a library-wide open flag, and a map from user IDs to mailbox statuses and message maps.

    FastSpec: The abstract state records the node address, its fixed capacity, and its valid key-pointer pairs in strictly increasing key order.
    A key-pointer pair records the pointer associated with the key. The caller retains ownership of the pointed-to byte. The node operations only compare and
    copy the pointer.

    The single-node contracts take SiblingPtr to be nil. They cover populated nodes as well as the empty node. The new Go constructor reserves a non-nil leftmost marker. The decoder also accepts older
    images with a nil LeftmostPtr. *)

From stdpp Require Import sorting.

Record State := { (* Defines the Rocq type for one abstract FAST node. Each state records its address, capacity, and valid key-pointer pairs. *)
  node_addr : loc;       (* Address of the single node (loc). Each call in section 1 refers to this address. *)
  node_capacity : nat;   (* Maximum number of valid key-pointer pairs (nat). The address and capacity stay fixed across updates. *)
  node_valid_pairs : list (w64 * loc); (* Valid key-pointer pairs in this node, in key order. Each pair contains a key (w64) and its pointer (loc). *)
}.

Definition state_wf (s : State) : Prop := (* Given a node state s (State), states the conditions one must prove for s to be well-formed (Prop). *)
  s.(node_addr) <> null /\                                        (* The node has a non-null address. *)
  (0 < Z.of_nat s.(node_capacity) < 2^63 - 1)%Z /\                (* The capacity is in the range accepted by NewNode. *)
  (length s.(node_valid_pairs) <= s.(node_capacity))%nat /\                      (* A full node is allowed. The physical nil sentinel uses a separate slot. *)
  StronglySorted Z.lt (map (fun entry => uint.Z (fst entry)) s.(node_valid_pairs)) /\ (* Keys are strictly increasing in unsigned order. *)
  ~ In null (map snd s.(node_valid_pairs)) /\                                    (* Each valid pair contains a non-null pointer. *)
  NoDup (map snd s.(node_valid_pairs)).                                          (* Distinct valid pairs have distinct pointers. *)

(** ** Interpreting the physical records *)

(** MailAPI: [createMessages] turns an abstract mailbox snapshot into the message records returned to the caller. The connection between concrete
    files and abstract mail belongs to [InboxInv] in [MailTriples.v].

    FastSpec: Define a shared decoder for the leftmost pointer and record words. Start with the leftmost pointer. Visit slots in order and stop at the
    first nil right pointer. For each earlier slot, keep (key, right pointer) exactly when its left and right pointers differ.

    For example, with a nil leftmost pointer and distinct non-null pA and pB, [(10,pA) (25,pA) (40,pB) (_,nil)] decodes to [(10,pA) (40,pB)].
    The two copies of pA surround key 25. [recoverable_node_image] allows this interrupted shift even when Cnt is stale. In [clean_node_image],
    Cnt agrees with the number of valid pairs and the sentinel immediately follows them. *)

From Demo Require Import fast_bugfree.                                                                                      (* Imports the Node and Record types generated from fast_bugfree.go. *)

Record node_image := {                                                                                           (* Describe a concrete node at one instant by bundling its header and record slots. *)
  image_node : fast.Node.t;                                                                                      (* Hold the node fields, including the slice descriptor and writer metadata. *)
  image_records : list fast.Record.t                                                                             (* Hold the record slots belonging to that slice. *)
}.                                                                                                                  (* The proof using this image connects its fields and records to the underlying allocation. *)

Fixpoint valid_pairs (left_ptr : loc) (phys_records : list fast.Record.t) : list (w64 * loc) :=                     (* Fixpoint defines a recursive function. Starting with the left pointer, valid_pairs reads one record and calls itself on the rest until it reaches nil or runs out of records. *)
  match phys_records with                                                                                           (* Inspect the records still to be decoded. *)
  | nil => nil                                                                                                      (* An empty list contributes no pairs. Sentinel presence is checked separately below. *)
  | record :: rest =>                                                                                               (* Take the current record and the remaining records. *)
      let right_ptr := record.(fast.Record.Ptr') in                                                                 (* Read the pointer to the right of this key (loc). *)
      if decide (right_ptr = null) then nil                                                                         (* A nil right pointer ends the scan, even when the left pointer is also nil. Ignore this key and all later slots. *)
      else                                                                                                          (* Only a non-nil right pointer reaches the comparison below. *)
        let tail := valid_pairs right_ptr rest in                                                                   (* Decode the remaining records using this right pointer as the next left pointer. *)
        if decide (left_ptr = right_ptr) then tail                                                                  (* Equal pointers surround an invalid key. Skip it and return the remaining pairs. *)
        else (record.(fast.Record.Key'), right_ptr) :: tail                                                         (* Different pointers make the pair valid. Keep its key (w64) and right pointer (loc) before the remaining pairs. *)
  end.                                                                                                              (* Completes the definition of the decoder. *)

(** [phys_records] contains the slots of the Go Records slice at the node address in [s]. The heap proof supplies those records.
    Decoding is total on lists. A recoverable image additionally requires an actual sentinel, even when the node is full. *)
Definition recoverable_node_image (s : State) (node : fast.Node.t) (phys_records : list fast.Record.t) : Prop :=    (* States when these node fields and records represent recoverable contents for s (Prop). *)
  state_wf s /\                                                                                                     (* The abstract node state must satisfy the conditions from section 2. *)
  node.(fast.Node.SiblingPtr') = null /\                                                                            (* The sibling pointer is nil for the single-node scope. *)
  sint.Z node.(fast.Node.NodeCapacity') = Z.of_nat s.(node_capacity) /\                                             (* Interpret the Go capacity as signed and compare it with the abstract capacity. *)
  length phys_records = S s.(node_capacity) /\                                                                      (* The records slice has one extra slot so a full node can still have a nil sentinel. *)
  valid_pairs node.(fast.Node.LeftmostPtr') phys_records = s.(node_valid_pairs) /\                                  (* Decoding from the node’s leftmost pointer must give exactly its abstract valid pairs. *)
  exists entries sentinel unused,                                                                                   (* Choose the entries before the sentinel, the sentinel record, and the unused slots. *)
    phys_records = entries ++ sentinel :: unused /\                                                                 (* These three parts must account for the whole list of records in order. *)
    sentinel.(fast.Record.Ptr') = null /\                                                                           (* The chosen sentinel has a nil right pointer. Its key can have any value. *)
    ~ In null (map fast.Record.Ptr' entries) /\                                                                     (* Every earlier right pointer is non-nil, so this is the first sentinel. *)
    let ptrs := node.(fast.Node.LeftmostPtr') :: map fast.Record.Ptr' entries in                                    (* Collect the leftmost pointer followed by the right pointers of all entries before the sentinel. *)
    (NoDup ptrs \/ exists before ptr after,                                                                         (* Either every pointer is distinct, or one pointer occurs twice in adjacent positions. *)
       ptrs = before ++ ptr :: ptr :: after /\ NoDup (before ++ ptr :: after)).                                     (* Removing one copy from that adjacent pair must leave all pointers distinct. *)

Definition clean_node_image (s : State) (node : fast.Node.t) (phys_records : list fast.Record.t) : Prop :=          (* States when the node fields and records form a clean image for s (Prop). *)
  recoverable_node_image s node phys_records /\                                                                     (* Every clean image must also satisfy the recoverable-image conditions above. *)
  sint.Z node.(fast.Node.Cnt') = Z.of_nat (length s.(node_valid_pairs)) /\                                          (* The Go count (Cnt) must equal the number of valid key-pointer pairs. *)
  exists sentinel, nth_error phys_records (length s.(node_valid_pairs)) = Some sentinel /\                          (* There must be a record at the index immediately after the last valid pair. *)
                   sentinel.(fast.Record.Ptr') = null.                                                              (* That record must have a nil right pointer, so it is the sentinel. *)

(** ** Ordinary operation steps and caller preconditions *)

(** MailAPI: [Mail.step] gives the allowed effect of a call. For example, [Delete] on an open library requires a locked mailbox and an existing
    message ID. Its step removes that message.

    FastSpec: Give each operation a rule for its result and its effect on [node_valid_pairs].

    - Search preserves [node_valid_pairs]. It returns the pointer paired with the key, or a miss if the key is absent.

    - Insert requires a fresh key and a fresh non-null pointer. With room, it adds the pair in unsigned key order and returns true. At capacity it
      returns false and preserves the state.

    - Delete removes the requested pair and returns true if present. An absent key gives false and preserves the state.

    The paper describes inserts, deletes, and searches in terms of key-pointer pairs (FAST '18, sections 3 and 5).
    The full-node false result is the Go single-node API's choice. The Rust writers also check for an exhausted epoch, and Rust insert returns false
    for duplicate keys and invalid pointers. Here freshness is a caller precondition. A Go insert or delete that returns false may still clean physical slots. *)

Definition search_spec (pairs : list (w64 * loc)) (key : w64) : option loc :=                         (* Search for one key (w64) in the valid pairs and return its pointer, if present (option loc). *)
  option_map snd (List.find (fun entry => bool_decide (fst entry = key)) pairs).                      (* Find the matching key and take its pointer. An absent key gives None. *)

Fixpoint insert_spec (pairs : list (w64 * loc)) (key : w64) (ptr : loc) : list (w64 * loc) :=         (* Given a fresh key and pointer, form the new list of valid pairs in key order. *)
  match pairs with                                                                                    (* Inspect the remaining valid pairs. *)
  | nil => (key, ptr) :: nil                                                                          (* At the end, append the new pair. *)
  | entry :: rest =>                                                                                  (* Compare the new key with the first remaining key. *)
      if Z.ltb (uint.Z key) (uint.Z (fst entry)) then (key, ptr) :: pairs                             (* A smaller unsigned key goes immediately before this entry. *)
      else entry :: insert_spec rest key ptr                                                          (* Keep this entry and insert into the remaining pairs. *)
  end.                                                                                                (* The caller supplies key freshness, so an equal key cannot occur. *)

Fixpoint delete_spec (pairs : list (w64 * loc)) (key : w64) : list (w64 * loc) :=                     (* Given a key (w64), form the list of valid pairs remaining after deletion. *)
  match pairs with                                                                                    (* Inspect the remaining valid pairs. *)
  | nil => nil                                                                                        (* An empty list stays empty. *)
  | entry :: rest =>                                                                                  (* Examine the first remaining key-pointer pair. *)
      let tail := delete_spec rest key in                                                             (* Apply the same deletion rule to the remaining pairs. *)
      if bool_decide (fst entry = key) then tail                                                      (* Drop this pair if its key matches. *)
      else entry :: tail                                                                              (* Keep this pair in its original position relative to the others. *)
  end.                                                                                                (* In a well-formed node, at most one pair has the requested key. *)

Definition node_state_with_valid_pair_values (s : State) (pairs : list (w64 * loc)) : State :=        (* Return a new State with the supplied pairs, keeping the node address and capacity. *)
  {| node_addr := s.(node_addr); node_capacity := s.(node_capacity); node_valid_pairs := pairs |}.    (* Copy the address and capacity from the starting state. *)

Definition step {R : Type} (op : Op R) (before : State) (result : R) (after : State) : Prop :=        (* A legal ordinary step relates the operation, starting state, returned result, and ending state. *)
  state_wf before /\                                                                                  (* Calls start from a well-formed abstract node. *)
  let pairs := before.(node_valid_pairs) in                                                           (* Use the logical contents of this one node. *)
  match op in Op T return T -> Prop with                                                              (* The operation determines the type of its result. *)
  | LockFreeSearch addr key => fun answer =>                                                          (* Search takes a node address (loc) and key (w64); its result is a pair of pointers. *)
      addr = before.(node_addr) /\ after = before /\                                                  (* Search targets this node and preserves its state. *)
      answer = (match search_spec pairs key with Some ptr => ptr | None => null end, null)            (* Return the matching pointer or null. The sibling pointer is null for an isolated node. *)
  | FASTInsert addr key ptr => fun ok =>                                                              (* Insert takes a node address, key, and pointer; its result is a boolean. *)
      addr = before.(node_addr) /\ search_spec pairs key = None /\                                    (* The call targets this node and requires an absent key. *)
      ptr <> null /\ ~ In ptr (map snd pairs) /\                                                      (* The pointer must be non-null and distinct from the pointers in the valid pairs. *)
      (* IF THE LEFTMOST POINTER IS NIL, THE NON-NIL NEW POINTER ALREADY DIFFERS FROM IT. IF IT IS NON-NIL, THE GO INSERT CONTRACT MUST REQUIRE THE TWO TO DIFFER. *)
      if Nat.ltb (length pairs) before.(node_capacity) then                                           (* Check whether another valid pair fits. *)
        ok = true /\ after = node_state_with_valid_pair_values before (insert_spec pairs key ptr)     (* With room, require success and exactly the sorted insertion. *)
      else ok = false /\ after = before                                                               (* At capacity, insert returns false and preserves the entire abstract state. *)
  | FASTDelete addr key => fun deleted =>                                                             (* Delete takes a node address and key; its result is a boolean. *)
      addr = before.(node_addr) /\                                                                    (* The call targets this node. *)
      match search_spec pairs key with                                                                (* Look for the requested key in the starting state. *)
      | Some _ => deleted = true /\ after = node_state_with_valid_pair_values before (delete_spec pairs key)  (* If present, require success and remove exactly its pair. *)
      | None => deleted = false /\ after = before                                                     (* If the key is absent, delete returns false and preserves the entire abstract state. *)
      end                                                                                             (* Completes the two deletion outcomes. *)
  end result.                                                                                         (* Check the actual result against the rule for this operation. *)

(** ** Overlapping calls *)

(** MailAPI: [Pickup_Start] selects a snapshot. A delivery may add a message before [Pickup_End] returns the earlier snapshot.

    FastSpec: Define a correct answer for one node state. A hit returning p means (key, p) belongs to [node_valid_pairs]. A miss means no pair has that key.

    See [Concurrency.v] for the interference model and the theorem that the answer was correct for the node at some instant during the search. Prove there that reader loads
    and writer shifts, including cleanup steps that readers can observe, satisfy that model. *)

(** ** Crash steps and normal return *)

(** MailAPI: [crash_step] closes the library and clears the heap. The mailbox contents survive. [finish_step] has the same effect at the end of a run.
    [MailRefinement.v] registers the concrete reboot cleanup procedure.

    FastSpec: Define the old and new logical contents of an update and how an image decodes to its valid pairs. A normal return leaves the node available for
    another call.

    See [Durability.v] for the crash steps. Use the persistence rules for stores and flushes to determine which images can survive at each step.
    Prove that a crash during an update leaves the complete old or new contents, and that a crash after success preserves the new contents until
    another update. If a writer later calls [FASTRecover], prove that even a crash during cleanup preserves the valid pairs that survived. The
    current Go flush helper has an empty body.

    See [Concurrency.v] for a search that runs before the next writer cleans the node, under the stated restart and interference assumptions. *)

(** ** Client operations and mailbox-specific protocols *)

(** MailAPI: [Open], [Lock], and [Unlock] are client operations. Pickup and delivery each wrap two abstract steps. Helpers allocate the pickup result
    slice and track read access to the delivery input. [DataOp] specifies which client heap operations are allowed.

    FastSpec: The client passes a key or pointer and receives a pointer or boolean. The writer takes the mutex internally.

    See [Concurrency.v] for writer serialization and what a reader can observe between loads. See [Durability.v] for what can persist between
    stores made under that same mutex. *)

(** ** Initial state *)

(** MailAPI: [Mail.initP] starts with an empty heap, a closed library, and empty, unlocked mailboxes for user IDs 0 through 99.

    FastSpec: [initP] describes the node when [NewNode] returns. It has the returned address, the requested capacity, and an empty sequence of valid
    key-pointer pairs. A later proof of [NewNode] must connect the allocated records to this state using [clean_node_image]. In particular, the zero
    count and the nil pointer in the first record agree with an empty sequence. *)

Definition initP (returned_addr : loc) (requested_capacity : w64) (s : State) : Prop :=    (* The claim to prove (Prop) is that s (State) describes a well-formed node at returned_addr (loc) with requested_capacity (w64) and no valid key-pointer pairs. *)
  state_wf s /\                                                                            (* The node has a non-null address and a capacity strictly between zero and MaxInt64, as required by state_wf. *)
  s.(node_addr) = returned_addr /\                                                         (* This state describes the node whose address NewNode returned. *)
  Z.of_nat s.(node_capacity) = sint.Z requested_capacity /\                                (* The abstract capacity counts pairs (nat). Read the Go argument as a signed int64 to compare the two. *)
  s.(node_valid_pairs) = nil.                                                              (* A newly allocated node contains zero valid key-pointer pairs. *)

(** ** Packaging the state machine for refinement *)

(** MailAPI: [sem] groups ordinary, crash, and finish transitions. The [crash_step_val] and [finish_step_val] lemmas show those transitions have an
    outcome. Their [non_err] lemmas rule out errors. [Mail.l] packages the semantics, initial-state predicate, and trace projection.

    FastSpec: For a combined refinement, package the FAST rules for the chosen Perennial interface and discharge its layer obligations. These facts
    concern the abstract rules. Proving that Go stores leave an allowed persistent image is a separate obligation in [Durability.v]. *)

(* ====================================================================== *)
(** * Part II — Lemmas for using the abstract API *)
(* ====================================================================== *)

(** ** Reading the operation rules in either direction *)

(** MailAPILemmas: [delete_step_inv] derives the facts needed for a pending delete. [deliver_start_step_inv_do] takes the abstract delivery-start step
    and provides the updated abstract state.

    FastSpec: Each equivalence below can be read in two directions. Starting with a legal operation step, derive facts about its result and the
    node's valid pairs. Starting with those facts, justify the corresponding abstract step. For search, both directions refer to one state.
    [Concurrency.v] must establish when that state existed during the search. The search lemmas come first because the operation proofs use them. *)

(** *** Search facts used by the operation rules *)

Lemma search_spec_some_iff pairs key ptr :                                                                      (* For a key (w64) and pointer (loc), search in a strictly ordered list finds this pointer exactly when the pair occurs. *)
  StronglySorted Z.lt (map (fun entry => uint.Z (fst entry)) pairs) ->                                          (* Strict unsigned key order ensures there is at most one pair for this key. *)
  (search_spec pairs key = Some ptr <-> In (key, ptr) pairs).                                                   (* The forward direction identifies the exact pair. The reverse direction justifies returning its pointer. *)
Proof.                                                                                                          (* Induct over the list that search examines. *)
  induction pairs as [|[first_key first_ptr] rest IH]; intros Hsorted.                                          (* Consider an empty node, then a first pair followed by the remaining pairs. *)
  - cbn [search_spec List.find option_map In]. intuition discriminate.                                          (* An empty list contains no pair and yields no pointer. *)
  - apply StronglySorted_inv in Hsorted as [Hrest Hgreater].                                                    (* The remaining keys are sorted and each is greater than the first key. *)
    unfold search_spec. cbn [List.find fst]. case_bool_decide as Hkey.                                          (* Check whether the first key matches the requested key. *)
    + subst first_key. cbn [option_map snd In]. split.                                                          (* On a match, search returns the first pointer. *)
      * intros Heq. inversion Heq. now left.                                                                    (* If search returned ptr, the first pair contains that exact pointer. *)
      * intros [Heq | Hin]; first congruence.                                                                   (* Conversely, membership at the first position identifies the pointer immediately. *)
        apply (in_map (fun entry : w64 * loc => uint.Z (fst entry))) in Hin.                                    (* Membership in the rest would put the same unsigned key among the remaining keys. *)
        rewrite List.Forall_forall in Hgreater. exfalso. exact (Z.lt_irrefl _ (Hgreater _ Hin)).                (* That would make the key strictly greater than itself. *)
    + fold (search_spec rest key). rewrite (IH Hrest). cbn [In]. intuition congruence.                          (* On a different first key, both search and pair membership reduce to the remaining pairs. *)
Qed.                                                                                                            (* This fact can be reused for any strictly ordered sequence of valid pairs. *)

Lemma search_spec_none_iff pairs key :                                                                          (* For any list of pairs and key (w64), a search miss means every pointer for this key is absent. *)
  search_spec pairs key = None <-> forall ptr, ~ In (key, ptr) pairs.                                           (* Absence of the key rules out every pair whose first component is that key. *)
Proof.                                                                                                          (* Check the list in search order. *)
  induction pairs as [|[first_key first_ptr] rest IH].                                                          (* Treat the empty list and the first pair separately. *)
  - cbn [search_spec List.find option_map In]. tauto.                                                           (* The empty list misses every key. *)
  - unfold search_spec. cbn [List.find fst]. case_bool_decide as Hkey.                                          (* Compare the requested key to the first key. *)
    + subst first_key. split; first discriminate.                                                               (* A match returns the first pointer, so a miss is impossible. *)
      intros Habsent. exfalso. apply (Habsent first_ptr). now left.                                             (* The first pair also contradicts the claim that every pointer for this key is absent. *)
    + fold (search_spec rest key). rewrite IH. cbn [In]. split.                                                 (* A different first key leaves exactly the absence condition for the rest. *)
      * intros Habsent ptr [Heq | Hin]; first congruence. exact (Habsent ptr Hin).                              (* A pair at the head has the wrong key and a pair in the tail contradicts absence there. *)
      * intros Habsent ptr Hin. apply (Habsent ptr). now right.                                                 (* Any pair in the tail is also in the original list. *)
Qed.                                                                                                            (* This absence rule also applies to an empty node. *)

(** *** Search *)

Lemma search_step_hit_iff addr key ptr before after :                                                           (* Search for key (w64) at addr (loc) can return ptr (loc) exactly when (key, ptr) belongs to the targeted state and after = before. *)
  ptr <> null ->                                                                                                (* A hit uses a non-null pointer because the API uses null for a miss. *)
  (step (LockFreeSearch addr key) before (ptr, null) after <->                                                  (* The result contains the matching pointer and the isolated node's nil sibling pointer. *)
   state_wf before /\ addr = before.(node_addr) /\ after = before /\                                            (* The search targets a well-formed node and preserves its entire abstract state. *)
   In (key, ptr) before.(node_valid_pairs)).                                                                    (* The exact key and returned pointer must occur together in that state. *)
Proof.                                                                                                          (* Use the Part I step and the search fact for strictly ordered keys. *)
  intros Hnonnull. unfold step. split.                                                                          (* Read the step forward first, then construct it from the facts. *)
  - intros (Hwf & Haddr & Hafter & Hanswer). refine (conj Hwf (conj Haddr (conj Hafter _))).                    (* Keep the state, address, and unchanged-state conditions from the step. *)
    destruct Hwf as (_ & _ & _ & Hsorted & _).                                                                  (* Well-formedness supplies the unsigned key ordering needed for search. *)
    apply (proj1 (search_spec_some_iff _ _ _ Hsorted)).                                                         (* It suffices to identify the pointer returned by abstract search. *)
    destruct (search_spec _ key); congruence.                                                                   (* The non-null result rules out a miss and identifies the pointer on a hit. *)
  - intros (Hwf & Haddr & Hafter & Hin). split; first exact Hwf.                                                (* For the reverse direction, keep the well-formed starting state. *)
    destruct Hwf as (_ & _ & _ & Hsorted & _).                                                                  (* Use the node's key order to recover the search result from membership. *)
    rewrite (proj2 (search_spec_some_iff _ _ _ Hsorted) Hin). auto.                                             (* The exact pair justifies the returned pointer and the search leaves the state unchanged. *)
Qed.                                                                                                            (* Either direction can be used at a chosen abstract node state. *)

Lemma search_step_miss_iff addr key before after :                                                              (* Search for key (w64) at addr (loc) can miss exactly when no valid pair has that key and after = before. *)
  step (LockFreeSearch addr key) before (null, null) after <->                                                  (* The first nil denotes a miss and the second is the isolated node's sibling pointer. *)
  state_wf before /\ addr = before.(node_addr) /\ after = before /\                                             (* The search targets a well-formed node and preserves its entire abstract state. *)
  (forall ptr, ~ In (key, ptr) before.(node_valid_pairs)).                                                      (* No valid pair in that state has the requested key. *)
Proof.                                                                                                          (* Distinguish a missing key from a stored pointer. *)
  unfold step. rewrite <- search_spec_none_iff. split.                                                          (* Express absence as search returning None, then prove both directions. *)
  - intros (Hwf & Haddr & Hafter & Hanswer). split; first exact Hwf.                                            (* Retain the starting state conditions. *)
    split; first exact Haddr. split; first exact Hafter.                                                        (* Keep the target address and ending state from the search step. *)
    destruct (search_spec _ key) as [ptr|] eqn:Hsearch; last reflexivity.                                       (* A search miss already gives the desired result. *)
    destruct Hwf as (_ & _ & _ & Hsorted & Hnonnull & _).                                                       (* Every valid pair in a well-formed node has a non-null pointer. *)
    apply (proj1 (search_spec_some_iff _ _ _ Hsorted)) in Hsearch.                                              (* If search found a pointer, its pair occurs in the starting node. *)
    inversion Hanswer; subst. exfalso. apply Hnonnull. exact (in_map snd _ _ Hsearch).                          (* Returning nil for that pair would put nil among the valid pointers. *)
  - intros (Hwf & Haddr & Hafter & Hsearch). rewrite Hsearch. auto.                                             (* An absent key gives the nil result required by the step. *)
Qed.                                                                                                            (* This describes a miss at one node state. *)

(** *** Insert *)

Lemma insert_step_success_iff addr key ptr before after :                                                       (* A valid insert of (key, ptr) returns true exactly when the node has room and the ending state contains the specified insertion. *)
  step (FASTInsert addr key ptr) before true after <->                                                          (* Read a successful step forward, or justify it from the facts below. *)
  state_wf before /\ addr = before.(node_addr) /\ search_spec before.(node_valid_pairs) key = None /\           (* The target is well-formed and the key is absent. *)
  ptr <> null /\ ~ In ptr (map snd before.(node_valid_pairs)) /\                                                (* The supplied pointer is non-null and distinct from all valid pointers. *)
  (length before.(node_valid_pairs) < before.(node_capacity))%nat /\                                            (* There is room for one more pair. *)
  after = node_state_with_valid_pair_values before (insert_spec before.(node_valid_pairs) key ptr).             (* The ending state has exactly the sorted insertion at the same address and capacity. *)
Proof.                                                                                                          (* Open the insert step and inspect its capacity test. *)
  unfold step. destruct (Nat.ltb_spec0 (length before.(node_valid_pairs)) before.(node_capacity)).              (* Separate the branch with room from the branch at capacity. *)
  all: intuition congruence.                                                                                    (* Only the branch with room can return true. *)
Qed.                                                                                                            (* This rule records all abstract caller preconditions for a successful insert. *)

Lemma insert_step_full_iff addr key ptr before after :                                                          (* A valid insert of (key, ptr) returns false exactly when the node is full and the ending state equals the starting state. *)
  step (FASTInsert addr key ptr) before false after <->                                                         (* Derive the facts below from an insert that returns false, or use them to justify that result. *)
  state_wf before /\ addr = before.(node_addr) /\ search_spec before.(node_valid_pairs) key = None /\           (* The same target and key preconditions apply even at capacity. *)
  ptr <> null /\ ~ In ptr (map snd before.(node_valid_pairs)) /\                                                (* The same pointer preconditions also apply. *)
  length before.(node_valid_pairs) = before.(node_capacity) /\ after = before.                                  (* On a full node, insert returns false and preserves all its valid pairs. *)
Proof.                                                                                                          (* Use the capacity bound in state_wf to distinguish a full node from an oversized list. *)
  unfold step. destruct (Nat.ltb_spec0 (length before.(node_valid_pairs)) before.(node_capacity)).              (* Split on whether another valid pair fits. *)
  - intuition (congruence || lia).                                                                              (* With room, the result must be true and equality with capacity is impossible. *)
  - assert (state_wf before -> (length before.(node_valid_pairs) <= before.(node_capacity))%nat) as Hbound.     (* A well-formed node holds at most its capacity. *)
    { intros (_ & _ & Hlen & _). exact Hlen. }                                                                  (* Take the length bound directly from the starting state's well-formedness. *)
    intuition (congruence || lia).                                                                              (* With no room, that upper bound forces equality and the state stays unchanged. *)
Qed.                                                                                                            (* An insert that returns false still requires a fresh key and a fresh non-null pointer. *)

(** *** Delete *)

Lemma delete_step_success_iff addr key before after :                                                           (* A valid delete returns true exactly when key (w64) occurs in the starting state and the ending state removes its pair. *)
  step (FASTDelete addr key) before true after <->                                                              (* Read a successful deletion forward, or justify it from the facts below. *)
  state_wf before /\ addr = before.(node_addr) /\ (exists ptr, In (key, ptr) before.(node_valid_pairs)) /\      (* The node is well-formed and contains a valid pair for the requested key. *)
  after = node_state_with_valid_pair_values before (delete_spec before.(node_valid_pairs) key).                 (* The ending state removes that key and keeps the other pairs in order. *)
Proof.                                                                                                          (* Use the hit and miss search facts to identify the branch taken by delete. *)
  unfold step. split.                                                                                           (* First derive presence, then use it to construct the step. *)
  - intros (Hwf & Haddr & Hresult). split; first exact Hwf. split; first exact Haddr.                           (* Carry over the starting node and address conditions. *)
    destruct (search_spec _ key) as [ptr|] eqn:Hsearch; last intuition discriminate.                            (* A true result requires search to find a pointer. *)
    destruct Hwf as (_ & _ & _ & Hsorted & _). split; last tauto.                                               (* The step already supplies the exact ending state. *)
    exists ptr. exact (proj1 (search_spec_some_iff _ _ _ Hsorted) Hsearch).                                     (* The pointer found by search witnesses membership of the deleted pair. *)
  - intros (Hwf & Haddr & [ptr Hin] & Hafter). split; first exact Hwf.                                          (* Start the reverse direction with a valid pair for the key. *)
    destruct Hwf as (_ & _ & _ & Hsorted & _).                                                                  (* Strict ordering lets search identify that pair. *)
    rewrite (proj2 (search_spec_some_iff _ _ _ Hsorted) Hin). auto.                                             (* The matching pointer selects the true branch with the required ending state. *)
Qed.                                                                                                            (* The witness names the pair that was present before deletion. *)

Lemma delete_step_missing_iff addr key before after :                                                           (* A valid delete returns false exactly when key (w64) is absent from the starting state and the ending state equals it. *)
  step (FASTDelete addr key) before false after <->                                                             (* Derive the facts below from a delete that returns false, or use them to justify that result. *)
  state_wf before /\ addr = before.(node_addr) /\                                                               (* The call targets this well-formed node. *)
  (forall ptr, ~ In (key, ptr) before.(node_valid_pairs)) /\ after = before.                                    (* The key is absent and the whole abstract state is preserved. *)
Proof.                                                                                                          (* Convert absence to a search miss and inspect the delete rule. *)
  unfold step. rewrite <- search_spec_none_iff. destruct (search_spec _ key); intuition congruence.             (* Only a search miss can return false, and that branch keeps the starting state. *)
Qed.                                                                                                            (* Both directions cover deletion from an empty node as well. *)

(** ** Shared facts about contents and representations *)

(** *** Search results after insert and delete *)

(** MailAPILemmas: The mailbox contents form a finite map. For example, [delete_step_inv] establishes that looking up the requested ID yields a
    message body.

    FastSpec: Searching an empty sequence gives a miss. Within a well-formed node, each valid key has a unique pointer. An insert or delete that returns true changes
    the search result only for its own key. An insert or delete that returns false preserves the search result for every key. *)

Lemma search_spec_empty key : search_spec nil key = None.                                                       (* Searching an empty sequence of valid pairs for any key (w64) gives None (option loc). *)
Proof. reflexivity. Qed.                                                                                        (* The definition of search stops immediately on an empty list. *)

Lemma valid_pair_pointer_unique s key ptr1 ptr2 :                                                               (* In a well-formed node (State), two valid pairs with the same key (w64) must have the same pointer (loc). *)
  state_wf s -> In (key, ptr1) s.(node_valid_pairs) -> In (key, ptr2) s.(node_valid_pairs) -> ptr1 = ptr2.      (* Assume both pairs occur in this node and show their pointers are equal. *)
Proof.                                                                                                          (* Use the same search for both pairs. *)
  intros (_ & _ & _ & Hsorted & _) Hin1 Hin2.                                                                   (* Well-formedness supplies strict unsigned key order. *)
  apply (proj2 (search_spec_some_iff _ _ _ Hsorted)) in Hin1, Hin2.                                             (* Each membership fact identifies the result of search on this key. *)
  congruence.                                                                                                   (* The same result cannot contain two different pointers. *)
Qed.                                                                                                            (* This gives pointer uniqueness at a single node state. *)

Local Lemma search_spec_first_pair first_key first_ptr rest key :                                               (* To search a nonempty list for key (w64), compare it with the first pair's key. *)
  search_spec ((first_key, first_ptr) :: rest) key =                                                            (* The list starts with (first_key, first_ptr), followed by rest. *)
    if bool_decide (first_key = key) then Some first_ptr else search_spec rest key.                             (* A match returns first_ptr (loc). If the first key differs, search the remaining pairs. *)
Proof.                                                                                                          (* Expose the first comparison in the definition of search. *)
  unfold search_spec. cbn [List.find fst]. case_bool_decide; reflexivity.                                       (* In each branch, both sides return the same optional pointer. *)
Qed.                                                                                                            (* The insert and delete proofs below use this equation on the first pair. *)

Lemma search_spec_after_insert pairs key ptr search_key :                                                       (* Adding a fresh (key, ptr) changes the search result only for key, whose result becomes Some ptr. *)
  search_spec pairs key = None ->                                                                               (* The inserted key (w64) must be absent before insertion. *)
  search_spec (insert_spec pairs key ptr) search_key =                                                          (* Search for any key (w64) in the valid pairs produced by insert_spec. *)
    if bool_decide (key = search_key) then Some ptr else search_spec pairs search_key.                          (* The inserted key returns its new pointer (loc). Every other key keeps its previous result (option loc). *)
Proof.                                                                                                          (* Follow the position where insert_spec places the new pair. *)
  induction pairs as [|[first_key first_ptr] rest IH]; intros Hfresh.                                           (* Consider inserting into an empty list or a list beginning with one pair. *)
  - cbn [insert_spec]. apply search_spec_first_pair.                                                            (* In an empty node the inserted pair is the only one search can find. *)
  - cbn [insert_spec fst]. destruct (Z.ltb (uint.Z key) (uint.Z first_key)).                                    (* Compare the new key with the first key in unsigned order. *)
    + apply search_spec_first_pair.                                                                             (* Insertion at the front gives an immediate match or continues into the original list. *)
    + rewrite search_spec_first_pair in Hfresh. case_bool_decide as Hfirst; first discriminate.                 (* Freshness rules out a matching first key and gives absence in the remaining pairs. *)
      rewrite !search_spec_first_pair (IH Hfresh).                                                              (* Use the induction result for insertion after the first pair. *)
      repeat case_bool_decide; congruence.                                                                      (* The search key can match the first key or the inserted key, but those keys are distinct. *)
Qed.                                                                                                            (* The equation accounts for insertions at the first, middle, and last positions. *)

Lemma search_spec_after_delete pairs key search_key :                                                           (* Removing key (w64) makes a search for it miss and preserves the result for every other search key (w64). *)
  search_spec (delete_spec pairs key) search_key =                                                              (* Search for the requested key after delete_spec has removed pairs for key. *)
    if bool_decide (key = search_key) then None else search_spec pairs search_key.                              (* The deleted key gives None. A different key keeps its previous pointer or miss (option loc). *)
Proof.                                                                                                          (* Follow the pairs that delete_spec keeps or removes. *)
  induction pairs as [|[first_key first_ptr] rest IH].                                                          (* Start with an empty list, then consider the first pair and the rest. *)
  - cbn [delete_spec]. rewrite search_spec_empty. case_bool_decide; reflexivity.                                (* An empty list misses both the deleted key and every other key. *)
  - cbn [delete_spec fst]. destruct (bool_decide (first_key = key)) eqn:Hfirst.                                 (* Decide whether deletion removes the first pair. *)
    + apply bool_decide_eq_true_1 in Hfirst. subst first_key.                                                   (* A matching first pair is removed, so the ending search starts in the rest. *)
      rewrite IH search_spec_first_pair. case_bool_decide; reflexivity.                                         (* The removed key misses and every different key gives its original result. *)
    + apply bool_decide_eq_false_1 in Hfirst. rewrite !search_spec_first_pair IH.                               (* A different first key stays in place. Use the induction result for the remaining pairs. *)
      repeat case_bool_decide; congruence.                                                                      (* Looking up the first key still finds its pointer and the deleted key misses. *)
Qed.                                                                                                            (* Deletion preserves both hits and misses for keys other than the one removed. *)

Lemma search_after_insert_returns_true addr key ptr before after search_key :                                   (* When FASTInsert returns true, the inserted key finds its pointer and all other keys keep their previous search results. *)
  step (FASTInsert addr key ptr) before true after ->                                                           (* Assume a legal abstract insert of key (w64) and ptr (loc) that returns true. *)
  search_spec after.(node_valid_pairs) search_key =                                                             (* Search for any key (w64) in the ending node state. *)
    if bool_decide (key = search_key) then Some ptr else search_spec before.(node_valid_pairs) search_key.      (* Use the new pointer for the inserted key or the previous search result for any other key. *)
Proof.                                                                                                          (* Get the actual ending sequence from the Part II insert rule. *)
  intros Hstep. apply insert_step_success_iff in Hstep as (_ & _ & Hfresh & _ & _ & _ & ->).                    (* The rule gives an absent key and the exact list produced by insert_spec. *)
  exact (search_spec_after_insert _ _ _ _ Hfresh).                                                              (* Apply the insertion equation to that list. *)
Qed.                                                                                                            (* The step supplies freshness as part of the legal call. *)

Lemma search_after_delete_returns_true addr key before after search_key :                                       (* When FASTDelete returns true, the deleted key misses and all other keys keep their previous search results. *)
  step (FASTDelete addr key) before true after ->                                                               (* Assume a legal abstract delete of key (w64) that returns true. *)
  search_spec after.(node_valid_pairs) search_key =                                                             (* Search for any key (w64) in the ending node state. *)
    if bool_decide (key = search_key) then None else search_spec before.(node_valid_pairs) search_key.          (* Return None for the deleted key or the previous search result for any other key. *)
Proof.                                                                                                          (* Use the Part II delete rule to identify the ending sequence. *)
  intros Hstep. apply delete_step_success_iff in Hstep as (_ & _ & _ & ->).                                     (* The ending state contains exactly the list produced by delete_spec. *)
  apply search_spec_after_delete.                                                                               (* Apply the deletion equation to that list. *)
Qed.                                                                                                            (* The equation includes the case where deletion removes the last remaining pair. *)

Lemma search_after_insert_returns_false addr key ptr before after search_key :                                  (* When FASTInsert returns false, every key gives the same search result before and after the call. *)
  step (FASTInsert addr key ptr) before false after ->                                                          (* Assume an insert of a fresh key and pointer into a full node. *)
  search_spec after.(node_valid_pairs) search_key = search_spec before.(node_valid_pairs) search_key.           (* For any search key (w64), both states give the same optional pointer (option loc). *)
Proof.                                                                                                          (* Use the unchanged state from the insert rule. *)
  intros Hstep. apply insert_step_full_iff in Hstep as (_ & _ & _ & _ & _ & _ & ->). reflexivity.               (* An insert that returns false leaves the two search expressions identical. *)
Qed.                                                                                                            (* This covers the attempted key and every other key. *)

Lemma search_after_delete_returns_false addr key before after search_key :                                      (* When FASTDelete returns false, every key gives the same search result before and after the call. *)
  step (FASTDelete addr key) before false after ->                                                              (* Assume a delete whose requested key is absent. *)
  search_spec after.(node_valid_pairs) search_key = search_spec before.(node_valid_pairs) search_key.           (* For any search key (w64), both states give the same optional pointer (option loc). *)
Proof.                                                                                                          (* Use the unchanged state from the delete rule. *)
  intros Hstep. apply delete_step_missing_iff in Hstep as (_ & _ & _ & ->). reflexivity.                        (* A delete that returns false leaves the two search expressions identical. *)
Qed.                                                                                                            (* This covers both an empty node and a populated node missing the requested key. *)

(** *** Operations preserve well-formedness *)

(** MailAPILemmas: Mailboat uses operation rules to derive facts about the abstract mailbox state.
    FastSpec: The ending state of each ordinary step must meet the starting-state conditions for the next call. The list facts below handle the
    two operations that change the valid pairs. *)

Local Lemma insert_spec_pairs pairs key ptr :                                                                   (* The pairs returned by insert_spec are exactly the old pairs plus one occurrence of (key, ptr). *)
  Permutation ((key, ptr) :: pairs) (insert_spec pairs key ptr).                                                (* Permutation means both lists contain the same pairs with the same multiplicities, allowing a different order. *)
Proof.                                                                                                          (* Follow the insertion position through the list. *)
  induction pairs as [|entry rest IH]; cbn [insert_spec]; first reflexivity.                                    (* Inserting into an empty list gives exactly the new pair. *)
  destruct (Z.ltb (uint.Z key) (uint.Z (fst entry))); first reflexivity.                                        (* If the new pair goes first, the two lists already coincide. *)
  etransitivity; [apply perm_swap | now apply perm_skip].                                                       (* Otherwise move the old first pair in front and use the induction result on the remaining pairs. *)
Qed.                                                                                                            (* This accounts for the length and the pointers after insertion. *)

Local Lemma insert_spec_preserves_key_order pairs key ptr :                                                     (* Inserting an absent key (w64) into a strictly ordered sequence preserves strict unsigned key order. *)
  let keys := map (fun entry : w64 * loc => uint.Z (fst entry)) in                                              (* Read each pair's key as an unsigned integer for this comparison. *)
  search_spec pairs key = None -> StronglySorted Z.lt (keys pairs) ->                                           (* The old sequence is ordered and does not contain the inserted key. *)
  StronglySorted Z.lt (keys (insert_spec pairs key ptr)).                                                       (* Every key still precedes only larger keys in the new sequence. *)
Proof.                                                                                                          (* Check the two possible positions of the new key relative to the first pair. *)
  cbv zeta. induction pairs as [|[first_key first_ptr] rest IH]; intros Hfresh Hsorted.                         (* Consider an empty list or one beginning with (first_key, first_ptr). *)
  - repeat constructor.                                                                                         (* A single key is strictly ordered. *)
  - apply StronglySorted_inv in Hsorted as [Hrest Hgreater].                                                    (* The remaining keys are ordered and all exceed first_key. *)
    rewrite search_spec_first_pair in Hfresh. case_bool_decide as Hdistinct; first discriminate.                (* Freshness implies the first key differs and the new key is absent from the rest. *)
    cbn [insert_spec fst]. destruct (Z.ltb_spec (uint.Z key) (uint.Z first_key)) as [Hlt | Hge].                (* Decide whether the new unsigned key precedes the first one. *)
    + constructor; first (constructor; assumption).                                                             (* Inserting at the front leaves the old ordered list as the tail. *)
      constructor; first exact Hlt. eapply Forall_impl; [exact Hgreater | ].                                    (* The new key is smaller than the first key and hence smaller than every key that follows. *)
      intros later Hlater. exact (Z.lt_trans _ _ _ Hlt Hlater).                                                 (* Use strict transitivity for the later keys. *)
    + assert (Hlt : (uint.Z first_key < uint.Z key)%Z).                                                         (* Inserting later requires the first key to be strictly smaller than the new one. *)
      { assert (uint.Z first_key <> uint.Z key) by (intro H; apply Hdistinct; now apply word.unsigned_inj). lia. }    (* Distinct 64-bit keys have distinct unsigned values, which rules out equality. *)
      constructor; first exact (IH Hfresh Hrest).                                                               (* The recursive insertion keeps the remaining keys ordered. *)
      pose proof (Permutation_map (fun e : w64 * loc => uint.Z (fst e)) (insert_spec_pairs rest key ptr)) as Hkeys.    (* The updated tail contains exactly the inserted unsigned key and the old tail's keys. *)
      eapply Permutation_Forall; [exact Hkeys | ]. constructor; assumption.                                     (* The first key is smaller than every member of that tail, regardless of their positions. *)
Qed.                                                                                                            (* This is the key-order fact needed by a successful insert. *)

Local Lemma delete_spec_sublist pairs key :                                                                     (* Deleting a key (w64) retains an ordered subsequence of the original pairs, in their original relative order. *)
  sublist (delete_spec pairs key) pairs.                                                                        (* The result can be obtained solely by dropping entries. *)
Proof.                                                                                                          (* Follow the first pair through the delete rule. *)
  induction pairs as [|entry rest IH]; cbn [delete_spec]; first constructor.                                    (* Deleting from an empty node leaves no pairs. *)
  case_bool_decide; [apply sublist_cons | apply sublist_skip]; exact IH.                                        (* Drop a matching pair, or retain a different pair before the remaining subsequence. *)
Qed.                                                                                                            (* The same subsequence relation applies to keys and pointers when projected from these pairs. *)

Local Lemma sublist_preserves_key_order (kept original : list Z) :                                              (* Keeping a subsequence of strictly increasing unsigned key values preserves their order. *)
  sublist kept original -> StronglySorted Z.lt original -> StronglySorted Z.lt kept.                            (* Every two retained keys occur in the same order as before. *)
Proof.                                                                                                          (* Follow the choices of which original keys were kept. *)
  intros Hsub. induction Hsub as [|key kept original Hsub IH|key kept original Hsub IH]; intros Hsorted.        (* Split into the empty, keep-first, and drop-first cases. *)
  - constructor.                                                                                                (* The empty key sequence is ordered. *)
  - apply StronglySorted_inv in Hsorted as [Htail Hgreater]. constructor; first exact (IH Htail).               (* Keeping the first key preserves the sorted tail by induction. *)
    apply Forall_forall. rewrite Forall_forall in Hgreater. intros later Hin. apply Hgreater.                   (* It remains to show each retained later key was among the original later keys. *)
    exact (sublist_subseteq _ _ Hsub later Hin).                                                                (* A subsequence contains only keys from its original sequence. *)
  - apply StronglySorted_inv in Hsorted as [Htail _]. exact (IH Htail).                                         (* Dropping the first key leaves a subsequence of the already sorted tail. *)
Qed.                                                                                                            (* Deletion can use this result on the sequence of unsigned keys. *)

Lemma step_preserves_state_wf {R} (op : Op R) before result after :                                             (* Every legal abstract operation leaves a well-formed node, ready for the next call. *)
  step op before result after -> state_wf after.                                                                (* Given the operation, its result (R), and its before and after states (State), prove all state_wf conditions for after. *)
Proof.                                                                                                          (* Inspect the operation and whether its abstract result changes the valid pairs. *)
  destruct op as [addr key | addr key ptr | addr key]; intros Hstep.                                            (* Each operation determines its own result type. *)
  - destruct Hstep as (Hwf & _ & -> & _). exact Hwf.                                                            (* Search leaves the entire starting state unchanged. *)
  - destruct result.                                                                                            (* A valid insert either adds one pair or returns false at capacity. *)
    + apply insert_step_success_iff in Hstep as (Hwf & _ & Hfresh & Hptr & Hunused & Hroom & ->).               (* Use the successful insert rule to obtain freshness, available room, and the exact ending state. *)
      destruct Hwf as (Haddr & Hcap & _ & Horder & Hnonnull & Hunique).                                         (* Reuse the address, capacity, key order, and pointer conditions of the starting state. *)
      pose proof (insert_spec_pairs before.(node_valid_pairs) key ptr) as Hpairs.                               (* The new sequence contains one additional pair. *)
      pose proof (Permutation_map snd Hpairs) as Hptrs.                                                         (* Projecting pointers gives the same permutation on pointer values. *)
      unfold state_wf. cbn [node_state_with_valid_pair_values node_addr node_capacity node_valid_pairs].        (* The state update copies the address and capacity and replaces the sequence of pairs. *)
      split; first exact Haddr. split; first exact Hcap.                                                        (* The existing address and capacity remain valid. *)
      split; first (rewrite <- (Permutation_length Hpairs); cbn [length]; lia).                                 (* The length increases by one and the step requires room for that pair. *)
      split; first exact (insert_spec_preserves_key_order _ _ _ Hfresh Horder).                                 (* Freshness and the insertion rule give strict key order. *)
      split.                                                                                                    (* Check the pointer conditions on the new sequence. *)
      * intros Hin. apply (Permutation_in _ (Permutation_sym Hptrs)) in Hin. cbn [map snd In] in Hin. tauto.    (* A nil pointer would have to be the new pointer or one of the old pointers. *)
      * rewrite <- Hptrs. constructor; last exact Hunique. now rewrite list_elem_of_In.                         (* The new pointer is fresh and all old pointers are distinct. *)
    + apply insert_step_full_iff in Hstep as (Hwf & _ & _ & _ & _ & _ & ->). exact Hwf.                         (* An insert that returns false leaves the starting state unchanged. *)
  - destruct result.                                                                                            (* A valid delete either removes a pair or returns false for an absent key. *)
    + apply delete_step_success_iff in Hstep as (Hwf & _ & _ & ->).                                             (* Use the successful delete rule to identify the ending pairs. *)
      destruct Hwf as (Haddr & Hcap & Hlen & Horder & Hnonnull & Hunique).                                      (* Take all well-formedness facts from the starting state. *)
      pose proof (delete_spec_sublist before.(node_valid_pairs) key) as Hsub.                                   (* Every remaining pair comes from the original sequence in order. *)
      pose proof (fmap_sublist snd _ _ Hsub) as Hptrs.                                                          (* The remaining pointers form a subsequence of the original pointers. *)
      unfold state_wf. cbn [node_state_with_valid_pair_values node_addr node_capacity node_valid_pairs].        (* Only the list of valid pairs changed. *)
      split; first exact Haddr. split; first exact Hcap.                                                        (* Deletion preserves the address and capacity. *)
      split; first (eapply Nat.le_trans; [apply (sublist_length _ _ Hsub) | exact Hlen]).                       (* The shorter or equal length still fits within the original capacity. *)
      split; first (eapply sublist_preserves_key_order; [apply fmap_sublist; exact Hsub | exact Horder]).       (* Project the retained keys to obtain an ordered subsequence. *)
      split; last exact (sublist_NoDup _ _ Hunique Hptrs).                                                      (* Taking a subsequence preserves pointer uniqueness. *)
      rewrite <- list_elem_of_In in Hnonnull. rewrite <- list_elem_of_In. intros Hin. apply Hnonnull.           (* A nil among the remaining pointers would have to occur in the original node. *)
      exact (sublist_subseteq _ _ Hptrs null Hin).                                                              (* The original pointer sequence already excludes nil. *)
    + apply delete_step_missing_iff in Hstep as (Hwf & _ & _ & ->). exact Hwf.                                  (* A delete that returns false leaves the starting state unchanged. *)
Qed.                                                                                                            (* The caller can use the ending state's well-formedness directly for its next abstract operation. *)

(** *** Decoder lemmas *)

(** MailAPILemmas: [MailAPILemmas.v] reasons about abstract mailbox and heap operations. Mailboat uses [InboxInv] in [MailTriples.v] when it needs to
    relate an on-disk message to an entry in the abstract map.

    FastSpec: FAST ’18 §3 uses a nil right pointer as the sentinel and ignores a key between equal pointers. In Verus, [durability.rs] defines [view]
    with both rules. [shift.rs] defines [visible] on the prefix supplied to it. Here [valid_pairs] reads the left pointer and the generated Record fields
    from one image. Once a cleanup proof establishes equal decoded pairs in two images, [search_same_valid_pairs] gives equal search results. *)

Lemma valid_pairs_empty left_ptr : valid_pairs left_ptr nil = nil.                                              (* An empty list of physical records decodes to an empty list of valid pairs for any starting left pointer (loc). *)
Proof. reflexivity. Qed.                                                                                        (* With no record to inspect, valid_pairs immediately returns the empty list. *)

Lemma valid_pairs_nil_right_pointer left_ptr record rest :                                                      (* A nil right pointer ends decoding at this record, for any left pointer and any remaining records. *)
  record.(fast.Record.Ptr') = null ->                                                                           (* The current record's right pointer (loc) is the nil sentinel. *)
  valid_pairs left_ptr (record :: rest) = nil.                                                                  (* Neither this record nor any later record contributes a key–pointer pair, even when left_ptr is nil. *)
Proof.                                                                                                          (* Check the sentinel before comparing the left and right pointers. *)
  intros Hnil. cbn [valid_pairs]. case_decide; congruence.                                                      (* The nil right pointer selects the stopping branch immediately. *)
Qed.                                                                                                            (* The key stored beside the nil pointer can have any value. *)

(*! nil (k, nil) . . . corollary: is a result that follows directly from something already proved !*)
Corollary valid_pairs_both_pointers_nil_stops key rest :                                                        (* For nil (key, nil), decoding stops at this record even if a later record has a non-nil pointer. *)
  valid_pairs null (fast.Record.mk key null :: rest) = nil.                                                     (* The left pointer (loc) and the record’s right pointer (loc) are nil. Any key (w64) and remaining records give no pairs from here. *)
Proof. apply valid_pairs_nil_right_pointer. reflexivity. Qed.                                                   (* The general sentinel rule applies because this record’s right pointer is nil. *)

Lemma valid_pairs_equal_pointers left_ptr record rest :                                                         (* Equal non-nil pointers on either side of a key cause the decoder to skip that key and continue. *)
  record.(fast.Record.Ptr') <> null ->                                                                          (* The current right pointer (loc) is non-nil, so decoding continues past the sentinel check. *)
  left_ptr = record.(fast.Record.Ptr') ->                                                                       (* The pointers immediately to the left and right of this key are equal. *)
  valid_pairs left_ptr (record :: rest) = valid_pairs record.(fast.Record.Ptr') rest.                           (* Skip this pair and use the current right pointer as the left pointer for the remaining records. *)
Proof.                                                                                                          (* Apply the two pointer comparisons made by valid_pairs. *)
  intros Hnonnull Hequal. cbn [valid_pairs]. repeat case_decide; congruence.                                    (* A non-nil right pointer passes the sentinel check, and equality selects the branch that skips the key. *)
Qed.                                                                                                            (* Only the current key is skipped. Later records can still contribute valid pairs. *)

Lemma valid_pairs_different_pointers left_ptr record rest :                                                     (* Different pointers around a key cause the decoder to keep its key–pointer pair when the right pointer is non-nil. *)
  record.(fast.Record.Ptr') <> null ->                                                                          (* The current right pointer (loc) is non-nil. *)
  left_ptr <> record.(fast.Record.Ptr') ->                                                                      (* The pointer on the left differs from the one on the right. *)
  valid_pairs left_ptr (record :: rest) =                                                                       (* Decode the list beginning at this record. *)
    (record.(fast.Record.Key'), record.(fast.Record.Ptr')) :: valid_pairs record.(fast.Record.Ptr') rest.       (* Keep the key (w64) and its right pointer (loc), then use that pointer as the next left pointer. *)
Proof.                                                                                                          (* Apply the sentinel check and then the pointer comparison. *)
  intros Hnonnull Hdifferent. cbn [valid_pairs]. repeat case_decide; congruence.                                (* With a non-nil right pointer and different neighbors, valid_pairs keeps this pair. *)
Qed.                                                                                                            (* This includes a first record with a nil leftmost pointer and a non-nil right pointer. *)

Lemma search_same_valid_pairs left1 records1 left2 records2 key :                                               (* If two physical images decode to the same valid pairs, searching either image for any key gives the same result. *)
  valid_pairs left1 records1 = valid_pairs left2 records2 ->                                                    (* Assume equality of the decoded sequences, each obtained from its own left pointer (loc) and physical records. *)
  search_spec (valid_pairs left1 records1) key = search_spec (valid_pairs left2 records2) key.                  (* For key (w64), both searches return the same pointer or both miss (option loc). *)
Proof. intros Hsame. now rewrite Hsame. Qed.                                                                    (* Replace the first decoded sequence with the equal second sequence in search_spec. *)

(** ** Mailboat-specific lemmas and proof support *)

(** MailAPILemmas: One group of lemmas reasons about opening the service and mailbox lock status. Another covers client heap loads and stores, slice
    append, byte-to-string conversion, and lock acquire/release. Auxiliary tactics rule out abstract error cases for well-behaved clients. Typeclass
    instances supply default state and lock values.

    FastSpec: The shared lemmas about operation results, search, and decoding are already proved above. Leave this subsection as a comment for now.
    When a proof needs a helper, put it in [Durability.v] if it concerns what survives a crash, or in [Concurrency.v] if it concerns what a reader
    can observe during a writer's update. If both proofs need the same fact about the abstract node or its decoded pairs, prove it once in [FastSpec.v]. *)
