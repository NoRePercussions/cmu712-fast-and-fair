(** * Sequential FAST, with no crashes

    This file states what three FAST operations should do to a key-value map.
    M is the spec map from keys to value pointers. G maps node addresses to
    snapshots, and node_addr is the address where a call starts.
    owns_valid_snapshot_map G M connects the Go heap to G and requires that
    decoding G yields M. The three operation proofs at the end are unfinished.

    A definition's return type helps you read it. A function returning a map
    or a list computes data. A function returning Prop states a condition you
    can prove about its inputs. A function returning iProp Σ builds an Iris
    assertion, which can express ownership of memory. *)

(** ** Proof setup *)
From stdpp Require Import gmap sorting. (* Imports finite maps and sorted-list predicates. *)
From New.golang Require Import theory. (* Imports the Goose Go semantics and proof notation. *)
From New.proof Require Import proof_prelude. (* Imports the standard Perennial proof tools. *)
From New.proof.sync_proof Require Import mutex. (* Imports the mutex predicate and lock proof rules. *)
From Demo Require Import fast. (* Imports the generated FAST types and functions. *)

Open Scope Z_scope.

(* The section makes the heap and Go semantics available to the definitions
   below. W groups the Go and FAST assumptions for use in proofs. *)
Section fast_proof.
Context `{hG : heapGS Σ, !ffi_semantics _ _}.
Context {sem : go.Semantics} {package_sem : fast.Assumptions}.
Collection W := sem + package_sem.
Set Default Proof Using "W".

(* The proof framework asks for a package-initialization assertion at a Go
   call. These local instances give math and FAST the assertion True and
   register it with the framework. *)
#[local] Instance : IsPkgInit (iProp Σ) code.math.pkg_id.math :=
  define_is_pkg_init True%I.
#[local] Instance : GetIsPkgInitWf (iProp Σ) code.math.pkg_id.math :=
  build_get_is_pkg_init_wf.
#[local] Instance : IsPkgInit (iProp Σ) pkg_id.fast :=
  define_is_pkg_init True%I.
#[local] Instance : GetIsPkgInitWf (iProp Σ) pkg_id.fast :=
  build_get_is_pkg_init_wf.

(** ** The spec map M *)

(* A binding associates a key with a payload address. Given the spec map M and a Go key,
   insert_spec returns a map with the supplied binding, delete_spec returns
   a map with that key removed, and search_spec returns an optional address.
   Each uses uint.Z to interpret the Go key as an unsigned integer. *)
Definition key_to_value_ptr_map : Type := gmap Z loc.
Definition insert_spec (M : key_to_value_ptr_map) (key : w64) (ptr : loc) : key_to_value_ptr_map :=
  <[uint.Z key := ptr]> M.
Definition delete_spec (M : key_to_value_ptr_map) (key : w64) : key_to_value_ptr_map :=
  delete (uint.Z key) M.
Definition search_spec (M : key_to_value_ptr_map) (key : w64) : option loc :=
  M !! uint.Z key.

(** ** From a node snapshot to a claim about memory *)

(** *** Snapshot data for one node and for the snapshot map *)

(* A node_snapshot describes what we expect to find at one address. The
   Records field holds a slice descriptor, so the snapshot separately lists
   its physical records. A physical record is any position in Records,
   whether it holds a valid pair, an invalid pair, the sentinel, or an unused entry.
   G associates each address with its snapshot. snapshot_is_leaf classifies
   a snapshot by its leftmost pointer. *)
Record node_snapshot := {
  ns_fields : fast.Node.t; (* Generated node value, including the Records slice descriptor. *)
  ns_entries : list fast.Record.t; (* Records before the sentinel. *)
  ns_unused : list fast.Record.t; (* List of unused physical records after the sentinel. *)
  ns_sentinel_key : w64; (* Key of the physical record that holds the null sentinel. *)
  (* Key bounds are unnecessary for the map contracts.
  ns_lower : option Z; (* Optional inclusive lower key bound. *)
  ns_upper : option Z; (* Optional exclusive upper key bound. *)
  *)
}.

Definition node_addr_to_snapshot_map : Type := gmap loc node_snapshot.

Definition snapshot_is_leaf (s : node_snapshot) : Prop :=
  (ns_fields s).(fast.Node.LeftmostPtr') = null.

(* Definition within_bounds (s : node_snapshot) (key : Z) : Prop := (* Checks the key against the node's optional bounds. *)
  (match ns_lower s with None => True | Some lo => (lo <= key)%Z end) /\
  (match ns_upper s with None => True | Some hi => (key < hi)%Z end). *)

(** *** What it means to own one physical record *)

(* The next two declarations are local instances that Rocq can select for
   fast.Record.t. The first takes a physical record address, a record value,
   and a permission dq. It asserts that the Key and Ptr fields at that address
   hold the given values with permission dq. The obligation proves that
   overlapping permissions agree on the stored physical record. *)
#[local] Program Instance fast_record_ownership :
  TypedPointsto (Σ:=Σ) fast.Record.t :=
  {| typed_pointsto_def phys_record_addr phys_record dq :=
       ("Key" ∷ phys_record_addr.[fast.Record.t, "Key"] ↦{dq} phys_record.(fast.Record.Key') ∗
        "Ptr" ∷ phys_record_addr.[fast.Record.t, "Ptr"] ↦{dq} phys_record.(fast.Record.Ptr') ∗
        "_" ∷ True)%I |}.
Final Obligation. solve_typed_pointsto_agree. Qed.

(* The second instance identifies the Goose struct representation of a
   record value. Its subject is the value itself. The address and permission
   enter through the ownership rule above. These instances support reasoning
   about the record elements of the slice in node_ownership. *)
#[local] Instance fast_record_value_repr_for_ownership :
  IntoValTypedUnderlying fast.Record.t fast.Recordⁱᵐᵖˡ.
Proof. solve_into_val_typed_struct. Qed.

(** *** Heap ownership for one node and for the snapshot map *)

(* node_ownership node_addr s says we own the relevant fields and physical records of
   the node at address node_addr, and their contents match snapshot s.
   The H names label individual hypotheses when we unpack node_ownership:
   HRecords owns the field containing the slice descriptor.
   Hphys_records owns the entries, the null-pointer sentinel, and the unused physical records.
   HMutex is the assertion for the node's lock.
   %Hlength introduces the Rocq fact that the slice has NodeCapacity + 1
   physical records, including the sentinel. *)
Definition node_ownership (node_addr : loc) (s : node_snapshot) : iProp Σ :=
  let fields := ns_fields s in
    "HLeftmost" ∷ node_addr.[fast.Node.t, "LeftmostPtr"] ↦ fields.(fast.Node.LeftmostPtr') ∗
    "HSibling" ∷ node_addr.[fast.Node.t, "SiblingPtr"] ↦ fields.(fast.Node.SiblingPtr') ∗
    "HRecords" ∷ node_addr.[fast.Node.t, "Records"] ↦ fields.(fast.Node.Records') ∗
    "HCnt" ∷ node_addr.[fast.Node.t, "Cnt"] ↦ fields.(fast.Node.Cnt') ∗
    "HCapacity" ∷ node_addr.[fast.Node.t, "NodeCapacity"] ↦ fields.(fast.Node.NodeCapacity') ∗
    "HFlag" ∷ node_addr.[fast.Node.t, "SearchDirFlag"] ↦ fields.(fast.Node.SearchDirFlag') ∗
    "HMutex" ∷ is_Mutex node_addr.[fast.Node.t, "Lock"] True ∗
    "Hphys_records" ∷ fields.(fast.Node.Records') ↦*
        (ns_entries s ++
         fast.Record.mk (ns_sentinel_key s) null :: ns_unused s) ∗
    "%Hlength" ∷ ⌜(sint.Z fields.(fast.Node.Records').(slice.len) =
                      1 + sint.Z fields.(fast.Node.NodeCapacity'))%Z⌝.

(* snapshot_map_ownership G gives one node_ownership node_addr s for each node address and snapshot
   in G. The separating conjunction combines the resources for those nodes.
   Owning a pointer field gives us its stored address. To own the node at
   that address, we need a node_ownership for it. *)
Definition snapshot_map_ownership (G : node_addr_to_snapshot_map) : iProp Σ :=
  ([∗ map] node_addr ↦ s ∈ G, node_ownership node_addr s)%I.

(** ** Reading logical bindings from snapshot data *)

(** *** Decode one node's records *)

(* valid_pairs walks the entries from left to right. Each record stores
   a key and its right pointer. If the pointer repeats the previous one,
   the decoder skips that record. For example, given left = null and
   records (4,p), (7,p), (9,q) with distinct non-null p and q, the valid pairs
   are (4,p) and (9,q). This lets it ignore a stale physical record left by a shift. *)
Fixpoint valid_pairs (left : loc) (phys_records : list fast.Record.t)
    : list (Z * loc) :=
  match phys_records with
  | [] => []
  | phys_record :: rest =>
      let tail := valid_pairs phys_record.(fast.Record.Ptr') rest in
      if decide (phys_record.(fast.Record.Ptr') = left) then tail
      else (uint.Z phys_record.(fast.Record.Key'), phys_record.(fast.Record.Ptr')) :: tail
  end.

(** *** Decoding the snapshot map and decoding one node *)

(* valid_leaf_pairs collects valid pairs from every leaf in the snapshot map G. The function
   decode_snapshot_map_to_key_map builds a key-to-value-pointer map from those
   pairs. Internal nodes hold separators.
   owns_valid_snapshot_map requires these valid leaf pairs to have unique keys. *)
Definition valid_leaf_pairs (G : node_addr_to_snapshot_map) : list (Z * loc) :=
  concat (map (fun ns =>
    if decide (snapshot_is_leaf ns)
    then valid_pairs null (ns_entries ns)
    else []) (map snd (map_to_list G))).

Definition decode_snapshot_map_to_key_map (G : node_addr_to_snapshot_map) : key_to_value_ptr_map :=
  list_to_map (valid_leaf_pairs G).

(* The valid pairs from one node form its decoded node map. Lookup uses the
   decoded node map at node_addr and yields None if the node or key is missing.
   The search contract uses this lookup because a single call examines one leaf. *)
Definition decoded_node_map (s : node_snapshot) : key_to_value_ptr_map :=
  list_to_map (valid_pairs ((ns_fields s).(fast.Node.LeftmostPtr')) (ns_entries s)).

Definition lookup_key_in_one_nodes_decoded_map (G : node_addr_to_snapshot_map) (node_addr : loc) (key : w64)
    : option loc :=
  match G !! node_addr with
  | None => None
  | Some s => decoded_node_map s !! uint.Z key
  end.

(** ** What makes a snapshot a valid state of FAST? *)

(** *** Constraint on a new payload *)

(* The insert proof requires p to be non-null and unused by any key in the
   spec map M. FAST uses null as the sentinel and skips a record when its
   pointer equals the pointer immediately to its left. *)
Definition non_null_ptr_not_in_map (M : key_to_value_ptr_map) (p : loc) : Prop :=
  p ≠ null /\ (forall k, M !! k ≠ Some p).

(** *** Conditions on a single node and across nodes *)

(* Cnt counts all records before the sentinel, including invalid records.
   Each has a non-null pointer. Only the keys of valid pairs must be strictly
   increasing. The entries and unused physical records together fill the node's capacity,
   with one extra physical record for the sentinel as described by node_ownership. *)
Definition node_readable (s : node_snapshot) : Prop :=
  let entries := ns_entries s in
  let fields := ns_fields s in
  (Forall (fun phys_record => phys_record.(fast.Record.Ptr') ≠ null) entries /\
   (sint.Z fields.(fast.Node.Cnt') = Z.of_nat (length entries))%Z /\
   StronglySorted (fun (a b : Z * loc) => (a.1 < b.1)%Z)
                  (valid_pairs fields.(fast.Node.LeftmostPtr') entries)) /\
  (Z.of_nat (length entries + length (ns_unused s)) =
    sint.Z fields.(fast.Node.NodeCapacity'))%Z /\
  (0 < sint.Z fields.(fast.Node.NodeCapacity') < 2^63 - 1)%Z.
  (* Removed the check that keys of valid pairs fall within the node bounds.
  (forall k p,
      In (k, p) (valid_pairs ((ns_fields s).(fast.Node.LeftmostPtr')) (ns_entries s)) ->
      within_bounds s k).
  *)

(** *** The assertion passed into and out of FAST calls *)

(* The pure part of owns_valid_snapshot_map G M requires non-null node
   addresses, sibling links that are null or point into G, and unique keys
   among the valid leaf pairs. Decoding G must yield M. Keys in M fit in an
   unsigned 64-bit integer and have distinct, non-null payload addresses.
   Every node in G must also be readable. The separate Iris assertion
   snapshot_map_ownership G supplies ownership of the nodes described by G. *)
(* The triples start at a supplied node. Root membership and internal
   child links are unnecessary because these calls do not traverse them. *)
Definition owns_valid_snapshot_map (G : node_addr_to_snapshot_map)
    (M : key_to_value_ptr_map) : iProp Σ :=
  ⌜(* root_node_addr <> null /\
        is_Some (G !! root_node_addr) /\ *)
    ((forall node_addr s, G !! node_addr = Some s ->
        node_addr ≠ null /\
        ((ns_fields s).(fast.Node.SiblingPtr') = null \/
         is_Some (G !! (ns_fields s).(fast.Node.SiblingPtr')))) /\
     (* Internal child link check
        ((ns_fields s).(fast.Node.LeftmostPtr') = null \/
         is_Some (G !! (ns_fields s).(fast.Node.LeftmostPtr'))) *)
     NoDup (map fst (valid_leaf_pairs G)) /\
     decode_snapshot_map_to_key_map G = M /\
     (forall (k : Z) (p : loc),
         M !! k = Some p -> (0 <= k < 2^64)%Z /\ p ≠ null) /\
     (forall (k1 k2 : Z) (p : loc),
         M !! k1 = Some p -> M !! k2 = Some p -> k1 = k2)) /\
    (forall node_addr s, G !! node_addr = Some s -> node_readable s)⌝ ∗
  snapshot_map_ownership G.

(** ** Starting nodes, sibling routes, and search results *)

(** *** Identify a leaf and read the first physical record *)

(* node_addr_is_leaf G node_addr says the snapshot at node_addr is a leaf.
   first_phys_record_key gives the key in the first physical record. For an empty node this is
   the sentinel key. Both sibling decisions below use that physical record. *)
Definition node_addr_is_leaf (G : node_addr_to_snapshot_map) (node_addr : loc) : Prop :=
  exists s, G !! node_addr = Some s /\ snapshot_is_leaf s.

Definition first_phys_record_key (s : node_snapshot) : w64 :=
  match ns_entries s with
  | [] => ns_sentinel_key s
  | phys_record :: _ => phys_record.(fast.Record.Key')
  end.

(** *** The route an insertion can follow *)

(* insert_redirect_to_sibling computes one step. Given G, node_addr, and the insert key, it
   returns the sibling's address if its first physical key is strictly smaller.
   None means stop at the current node. *)
Definition insert_redirect_to_sibling (G : node_addr_to_snapshot_map) (node_addr : loc) (key : w64)
    : option loc :=
  match G !! node_addr with
  | None => None
  | Some s =>
      match G !! (ns_fields s).(fast.Node.SiblingPtr') with
      | None => None
      | Some sibling_snapshot =>
          if decide ((uint.Z (first_phys_record_key sibling_snapshot) < uint.Z key)%Z)
          then Some ((ns_fields s).(fast.Node.SiblingPtr')) else None
      end
  end.

(* is_complete_insert_path G key node_addr visited_node_addrs checks a given list of node addresses.
   It must start at node_addr, follow every sibling redirect for key, and end at a
   node where insertion stops. *)
Inductive is_complete_insert_path (G : node_addr_to_snapshot_map) (key : w64)
    : loc -> list loc -> Prop :=
  | insert_path_stop node_addr :
      insert_redirect_to_sibling G node_addr key = None ->
      is_complete_insert_path G key node_addr [node_addr]
  | insert_path_redirect node_addr sibling_node_addr remaining_node_addrs :
      insert_redirect_to_sibling G node_addr key = Some sibling_node_addr ->
      is_complete_insert_path G key sibling_node_addr remaining_node_addrs ->
      is_complete_insert_path G key node_addr (node_addr :: remaining_node_addrs).

(* insert_has_finite_leaf_path G node_addr key asserts that a complete finite path
   exists from node_addr for key and that every node address on that path resolves to a leaf. *)
Definition insert_has_finite_leaf_path (G : node_addr_to_snapshot_map) (node_addr : loc) (key : w64) : Prop :=
  exists visited_node_addrs : list loc,
    is_complete_insert_path G key node_addr visited_node_addrs /\
    (forall path_node_addr, In path_node_addr visited_node_addrs -> node_addr_is_leaf G path_node_addr).
  (* Removed the final leaf's key-bound check and separate lookup.
     G !! target_node_addr = Some s /\ within_bounds s (uint.Z key). *)

(** *** The result of searching one leaf *)

(* On a miss in the supplied node, LockFreeSearch returns the sibling address
   for the caller to follow if the sibling exists and its first physical key
   is ≤ the requested key. Otherwise the returned sibling pointer is null. *)
Definition search_redirect_to_sibling (G : node_addr_to_snapshot_map) (node_addr : loc) (key : w64)
    : loc :=
  match G !! node_addr with
  | None => null
  | Some s =>
      match G !! (ns_fields s).(fast.Node.SiblingPtr') with
      | None => null
      | Some sibling_snapshot =>
          if decide ((uint.Z (first_phys_record_key sibling_snapshot) <= uint.Z key)%Z)
          then (ns_fields s).(fast.Node.SiblingPtr') else null
      end
  end.

(* one_node_search_result_is_correct specifies both pointers returned by a
   search at node_addr. On a hit, ptr is the payload from that
   node's decoded map and sibling_node_addr is null. On a miss, ptr is null and
   sibling_node_addr is the result of search_redirect_to_sibling. *)
Definition one_node_search_result_is_correct (G : node_addr_to_snapshot_map) (node_addr : loc) (key : w64)
    (ptr sibling_node_addr : loc) : Prop :=
  match lookup_key_in_one_nodes_decoded_map G node_addr key with
  | Some p => ptr = p /\ sibling_node_addr = null
  | None => ptr = null /\ sibling_node_addr = search_redirect_to_sibling G node_addr key
  end.

(** ** Proof lemmas for reading FAST records *)

(* The pointer immediately preceding the physical record at phys_record_idx. *)
Local Definition preceding_ptr (left : loc) (phys_records : list fast.Record.t) (phys_record_idx : nat) :=
  match phys_record_idx with
  | O => left
  | S j => default left (fast.Record.Ptr' <$> phys_records !! j)
  end.

Local Lemma valid_pairs_at left phys_records k p :
  (k,p) ∈ valid_pairs left phys_records ↔
  exists phys_record_idx phys_record, phys_records !! phys_record_idx = Some phys_record /\ uint.Z phys_record.(fast.Record.Key') = k /\
              phys_record.(fast.Record.Ptr') = p /\ preceding_ptr left phys_records phys_record_idx ≠ p.
Proof.
  revert left. induction phys_records as [|phys_record phys_records IH]; intros left.
  { simpl. split; [set_solver|intros ([|phys_record_idx] & t & H & _); discriminate]. }
  assert (Htail : forall phys_record_idx t, phys_records !! phys_record_idx = Some t ->
    preceding_ptr left (phys_record :: phys_records) (S phys_record_idx) = preceding_ptr phys_record.(fast.Record.Ptr') phys_records phys_record_idx).
  { intros [|phys_record_idx] t H; simpl; first done.
    destruct (phys_records !! phys_record_idx) eqn:E; first done.
    exfalso. apply lookup_ge_None_1 in E. apply lookup_lt_Some in H. lia. }
  simpl. destruct decide as [Heq|Hneq].
  - rewrite IH. split.
    + intros (phys_record_idx & t & H & ? & ? & ?). exists (S phys_record_idx), t. rewrite (Htail _ _ H). auto.
    + intros ([|phys_record_idx] & t & H & ? & ? & Hdiff).
      * simpl in *. naive_solver.
      * exists phys_record_idx,t. rewrite (Htail phys_record_idx t H) in Hdiff. auto.
  - rewrite elem_of_cons IH. split.
    + intros [Heq|(phys_record_idx & t & H & ? & ? & ?)].
      * exists O,phys_record. simpl. naive_solver.
      * exists (S phys_record_idx),t. rewrite (Htail _ _ H). auto.
    + intros ([|phys_record_idx] & t & H & ? & ? & Hdiff).
      * left. simpl in *. naive_solver.
      * right. exists phys_record_idx,t. rewrite (Htail phys_record_idx t H) in Hdiff. auto.
Qed.

Local Lemma sorted_pair_keys_nodup (pairs : list (Z * loc)) :
  StronglySorted (fun a b => a.1 < b.1) pairs -> NoDup (map fst pairs).
Proof.
  induction pairs as [|[k p] pairs IH]; intros H; simpl; first constructor.
  apply StronglySorted_cons in H as [Hgt Hs]. constructor; last by apply IH.
  intros Hin. apply list_elem_of_fmap in Hin as (x & -> & Hx).
  pose proof (proj1 (stdpp.list_relations.list.Forall_forall _ _) Hgt x Hx) as Hlt. simpl in Hlt. lia.
Qed.

Local Definition phys_record_hit s (key : w64) phys_record_idx (p : loc) : Prop :=
  exists phys_record, ns_entries s !! phys_record_idx = Some phys_record /\ phys_record.(fast.Record.Key') = key /\
            phys_record.(fast.Record.Ptr') = p /\
            preceding_ptr (ns_fields s).(fast.Node.LeftmostPtr') (ns_entries s) phys_record_idx ≠ p.

Local Lemma lookup_phys_record_hit s key p :
  node_readable s ->
  decoded_node_map s !! uint.Z key = Some p ↔ exists phys_record_idx, phys_record_hit s key phys_record_idx p.
Proof.
  intros [[_ [_ Hsort]] _]. unfold decoded_node_map.
  rewrite -(elem_of_list_to_map (M := gmap Z) _ _ _ (sorted_pair_keys_nodup _ Hsort)).
  rewrite valid_pairs_at. unfold phys_record_hit. split.
  - intros (phys_record_idx & phys_record & Hr & Hk & Hp & Hdiff). exists phys_record_idx,phys_record. repeat split; try done. word.
  - intros (phys_record_idx & phys_record & Hr & Hk & Hp & Hdiff). exists phys_record_idx,phys_record. by rewrite Hk.
Qed.

Local Lemma phys_record_hit_in_bounds s key phys_record_idx p :
  phys_record_hit s key phys_record_idx p -> (phys_record_idx < length (ns_entries s))%nat.
Proof. intros (phys_record & Hr & _). exact (lookup_lt_Some _ _ _ Hr). Qed.

Local Lemma lookup_no_hit s key :
  node_readable s -> (forall phys_record_idx p, phys_record_hit s key phys_record_idx p -> False) ->
  decoded_node_map s !! uint.Z key = None.
Proof.
  intros Hread Hnone. destruct (_ !! _) as [p|] eqn:E; last done.
  apply (lookup_phys_record_hit s key p Hread) in E as [phys_record_idx Hi]. exfalso. exact (Hnone phys_record_idx p Hi).
Qed.

(* Read an individual field while preserving ownership of the whole slice. *)
Local Lemma wp_record_Key s (phys_records : list fast.Record.t) (phys_record_idx : Z) phys_record :
  0 <= phys_record_idx -> phys_records !! Z.to_nat phys_record_idx = Some phys_record ->
  {{{ s ↦* phys_records }}}
    ![go.uint64] #(slice_index_ref fast.Record.t phys_record_idx s).[fast.Record.t, "Key"]
  {{{ RET #phys_record.(fast.Record.Key'); s ↦* phys_records }}}.
Proof.
  intros Hi Hr. iIntros (Φ) "Hphys_records HΦ".
  iDestruct (own_slice_elem_acc phys_record_idx with "Hphys_records") as "[Hr Hclose]"; [done|done|].
  iDestruct (typed_pointsto_not_null with "Hr") as %Hnonnull.
  iStructNamed "Hr".
  wp_apply (wp_load with "Key") as "Key".
  iApply "HΦ".
  iDestruct ("Hclose" $! phys_record with "[Key Ptr]") as "Hphys_records".
  { iApply typed_pointsto_combine; first done. simpl. iFrame. }
  rewrite list_insert_id; done.
Qed.

Local Lemma wp_record_Ptr s (phys_records : list fast.Record.t) (phys_record_idx : Z) phys_record :
  0 <= phys_record_idx -> phys_records !! Z.to_nat phys_record_idx = Some phys_record ->
  {{{ s ↦* phys_records }}}
    ![go.PointerType go.byte]
       #(slice_index_ref fast.Record.t phys_record_idx s).[fast.Record.t, "Ptr"]
  {{{ RET #phys_record.(fast.Record.Ptr'); s ↦* phys_records }}}.
Proof.
  intros Hi Hr. iIntros (Φ) "Hphys_records HΦ".
  iDestruct (own_slice_elem_acc phys_record_idx with "Hphys_records") as "[Hr Hclose]"; [done|done|].
  iDestruct (typed_pointsto_not_null with "Hr") as %Hnonnull.
  iStructNamed "Hr".
  wp_apply (wp_load with "Ptr") as "Ptr".
  iApply "HΦ".
  iDestruct ("Hclose" $! phys_record with "[Key Ptr]") as "Hphys_records".
  { iApply typed_pointsto_combine; first done. simpl. iFrame. }
  rewrite list_insert_id; done.
Qed.

Local Lemma wp_record_set_Key s (phys_records : list fast.Record.t) (phys_record_idx : Z) phys_record key :
  0 <= phys_record_idx -> phys_records !! Z.to_nat phys_record_idx = Some phys_record ->
  {{{ s ↦* phys_records }}}
    GoStore go.uint64
      (#(slice_index_ref fast.Record.t phys_record_idx s).[fast.Record.t, "Key"], #key)%V
  {{{ RET #(); s ↦* (<[Z.to_nat phys_record_idx := fast.Record.mk key phys_record.(fast.Record.Ptr')]> phys_records) }}}.
Proof.
  intros Hi Hr. iIntros (Φ) "Hphys_records HΦ".
  iDestruct (own_slice_elem_acc phys_record_idx with "Hphys_records") as "[Hr Hclose]"; [done|done|].
  iDestruct (typed_pointsto_not_null with "Hr") as %Hnonnull.
  iStructNamed "Hr".
  wp_apply (wp_store with "Key") as "Key".
  iApply "HΦ".
  iApply "Hclose". iApply typed_pointsto_combine; first done.
  simpl. iFrame.
Qed.

Local Lemma wp_record_set_Ptr s (phys_records : list fast.Record.t) (phys_record_idx : Z) phys_record (ptr : loc) :
  0 <= phys_record_idx -> phys_records !! Z.to_nat phys_record_idx = Some phys_record ->
  {{{ s ↦* phys_records }}}
    GoStore (go.PointerType go.byte)
      (#(slice_index_ref fast.Record.t phys_record_idx s).[fast.Record.t, "Ptr"], #ptr)%V
  {{{ RET #(); s ↦* (<[Z.to_nat phys_record_idx := fast.Record.mk phys_record.(fast.Record.Key') ptr]> phys_records) }}}.
Proof.
  intros Hi Hr. iIntros (Φ) "Hphys_records HΦ".
  iDestruct (own_slice_elem_acc phys_record_idx with "Hphys_records") as "[Hr Hclose]"; [done|done|].
  iDestruct (typed_pointsto_not_null with "Hr") as %Hnonnull.
  iStructNamed "Hr".
  wp_apply (wp_store with "Ptr") as "Ptr".
  iApply "HΦ".
  iApply "Hclose". iApply typed_pointsto_combine; first done.
  simpl. iFrame.
Qed.

Local Lemma wp_first_phys_record_key G node_addr s :
  G !! node_addr = Some s -> node_readable s ->
  {{{ snapshot_map_ownership G }}}
    ![go.uint64] (StructFieldRef fast.Record "Key"%go
       (IndexRef (go.SliceType fast.Record)
         (![go.SliceType fast.Record] #node_addr.[fast.Node.t,"Records"], #(W64 0))))
  {{{ RET #(first_phys_record_key s); snapshot_map_ownership G }}}.
Proof.
  intros Hs [_ [_ Hcapacity]]. iIntros (Φ) "HG HΦ".
  iDestruct (big_sepM_lookup_acc with "HG") as "[Hs Hclose]"; first exact Hs.
  iNamed "Hs". try wp_auto. rewrite decide_True; last word.
  wp_pures.
  destruct (ns_entries s) as [|phys_record phys_records] eqn:E;
    wp_apply (wp_record_Key _ _ 0 _ with "Hphys_records"); try done;
    iIntros "Hphys_records"; unfold first_phys_record_key; rewrite E;
    iApply "HΦ"; iApply "Hclose"; unfold node_ownership; rewrite E; iFrame; done.
Qed.

Local Definition scan_fields node_addr s : iProp Σ :=
  "HRecords" ∷ node_addr.[fast.Node.t, "Records"] ↦ (ns_fields s).(fast.Node.Records') ∗
  "HLeftmost" ∷ node_addr.[fast.Node.t, "LeftmostPtr"] ↦ (ns_fields s).(fast.Node.LeftmostPtr') ∗
  "HCnt" ∷ node_addr.[fast.Node.t, "Cnt"] ↦ (ns_fields s).(fast.Node.Cnt') ∗
  "Hphys_records" ∷ (ns_fields s).(fast.Node.Records') ↦*
      (ns_entries s ++ fast.Record.mk (ns_sentinel_key s) null :: ns_unused s).

Local Ltac scan_read lemma phys_record Hbound Hphys_record_lookup :=
  try wp_auto; rewrite decide_True; last exact Hbound;
  wp_pures;
  wp_apply (lemma _ _ _ phys_record with "Hphys_records"); [exact (proj1 Hbound)|exact Hphys_record_lookup|];
  iIntros "Hphys_records"; try wp_auto.

(* After either scan reads the key of physical record i, its left neighbor is read only for
   positive i. In both branches we get precisely preceding_ptr at that physical record. *)
Local Ltac scan_left node_addr s i i_ptr left_ptr Hbound :=
  let raw := constr:((ns_fields s).(fast.Node.Records')) in
  let phys_records := constr:(ns_entries s ++ fast.Record.mk (ns_sentinel_key s) null :: ns_unused s) in
  wp_if_join (fun v => ⌜v = execute_val⌝ ∗
    left_ptr ↦ preceding_ptr (ns_fields s).(fast.Node.LeftmostPtr') (ns_entries s) (Z.to_nat (sint.Z i)) ∗
    i_ptr ↦ i ∗ node_addr.[fast.Node.t,"Records"] ↦ raw ∗ raw ↦* phys_records)%I
    with "[left i HRecords Hphys_records]";
  [ let Hpos := fresh "Hpos" in
    assert (Hpos : 0 < sint.Z i) by word;
    let Hidx := fresh "Hidx" in
    assert (Hidx : sint.Z (word.sub i (W64 1)) = sint.Z i - 1) by (clear -Hpos; word);
    let j := fresh "j" in destruct (Z.to_nat (sint.Z i)) as [|j] eqn:Hj; first lia;
    let prev := fresh "prev" in let Hp := fresh "Hp" in
    destruct (lookup_lt_is_Some_2 (ns_entries s) j ltac:(lia)) as [prev Hp];
    let Hprevbound := fresh in
    assert (Hprevbound : 0 ≤ sint.Z (word.sub i (W64 1)) < sint.Z raw.(slice.len)) by lia;
    let Hphys_record_lookup := fresh in
    assert (Hphys_record_lookup : phys_records !! Z.to_nat (sint.Z (word.sub i (W64 1))) = Some prev) by
      (replace (Z.to_nat _) with j by lia; rewrite lookup_app_l; [exact Hp | eapply lookup_lt_Some; exact Hp]);
    scan_read wp_record_Ptr prev Hprevbound Hphys_record_lookup;
    simpl; rewrite Hp /=; iFrame; done
  | assert (Z.to_nat (sint.Z i) = O) as -> by word;
    simpl; iFrame; done
  | iIntros (?) "(-> & left & i & HRecords & Hphys_records)"; try wp_auto ].

Local Ltac scan_skip s key i Hr direction_bound :=
  let Hskip := fresh "Hskip" in
  assert (Hskip : forall p, phys_record_hit s key (Z.to_nat (sint.Z i)) p -> False) by
    (intros ? (t & Ht & Hk & Hp & Hd); rewrite Hr in Ht; injection Ht as <-; congruence);
  wp_for_post; iFrame; iPureIntro; split;
  [ word
  | intros j p Hhit; specialize (direction_bound j p Hhit);
    assert (j ≠ Z.to_nat (sint.Z i)) by (intros ->; exact (Hskip p Hhit)); word ].

Local Ltac scan_found s key i phys_record Hr Hbound Hphys_record_lookup Hreadable :=
  scan_read wp_record_Key phys_record Hbound Hphys_record_lookup;
  try (rewrite bool_decide_true; last done); try wp_auto;
  wp_for_post; iSplit; first done;
  iSplitL "HRecords HLeftmost HCnt Hphys_records"; first iFrame;
  iExists phys_record.(fast.Record.Ptr'); iFrame;
  let Hfound := fresh "Hfound" in
  assert (Hfound : decoded_node_map s !! uint.Z key = Some phys_record.(fast.Record.Ptr')) by
    (apply (lookup_phys_record_hit _ _ _ Hreadable); exists (Z.to_nat (sint.Z i)), phys_record; auto);
  rewrite Hfound; done.

(** ** Lazy repair before a write *)

Local Definition record_pair (phys_record : fast.Record.t) :=
  (uint.Z phys_record.(fast.Record.Key'), phys_record.(fast.Record.Ptr')).
Local Definition last_ptr (left : loc) (phys_records : list fast.Record.t) :=
  default left (fast.Record.Ptr' <$> stdpp.list_basics.list.last phys_records).

Local Lemma valid_pairs_append left xs ys :
  valid_pairs left (xs ++ ys) =
  valid_pairs left xs ++ valid_pairs (last_ptr left xs) ys.
Proof.
  revert left. induction xs as [|phys_record xs IH]; intros left; first done.
  simpl. rewrite IH. destruct decide; simpl;
    unfold last_ptr; rewrite last_cons; destruct (stdpp.list_basics.list.last xs); done.
Qed.

Local Definition first_phys_record_key_from_list (phys_records : list fast.Record.t) (sentinel : w64) :=
  match phys_records with [] => sentinel | phys_record :: _ => phys_record.(fast.Record.Key') end.

Local Definition updated_snapshot (s : node_snapshot) (phys_records unused : list fast.Record.t)
    (sentinel cnt flag : w64) : node_snapshot :=
  let f := ns_fields s in
  {| ns_fields := fast.Node.mk f.(fast.Node.LeftmostPtr') f.(fast.Node.Lock')
       f.(fast.Node.SiblingPtr') f.(fast.Node.Records') cnt f.(fast.Node.NodeCapacity') flag;
     ns_entries := phys_records; ns_unused := unused; ns_sentinel_key := sentinel |}.

Local Lemma wp_fast_fence :
  {{{ is_pkg_init pkg_id.fast }}} @! fast.mfenceIfNotTSO #() {{{ RET #(); True }}}.
Proof. wp_start. try wp_auto. by iApply "HΦ". Qed.
Local Lemma wp_fast_flush (l : loc) :
  {{{ is_pkg_init pkg_id.fast }}} @! fast.clflushWithMfence #l {{{ RET #(); True }}}.
Proof. wp_start. try wp_auto. by iApply "HΦ". Qed.
Local Lemma wp_fast_boundary (phys_record_idx : w64) :
  {{{ is_pkg_init pkg_id.fast }}} @! fast.recordAtCachelineBoundary #phys_record_idx
  {{{ (b : bool), RET #b; True }}}.
Proof. wp_start. try wp_auto. iApply "HΦ". done. Qed.

Local Lemma lookup_phys_record_after (xs ys : list fast.Record.t) phys_record phys_record_idx :
  phys_record_idx = length xs -> (xs ++ phys_record :: ys) !! phys_record_idx = Some phys_record.
Proof. intros ->. rewrite lookup_app_r // Nat.sub_diag //. Qed.
Local Lemma overwrite_phys_record_after (xs ys : list fast.Record.t) phys_record v phys_record_idx :
  phys_record_idx = length xs -> <[phys_record_idx := v]> (xs ++ phys_record :: ys) = xs ++ v :: ys.
Proof. intros ->. rewrite insert_app_r_alt // Nat.sub_diag //. Qed.

Local Ltac write_at lemma phys_record bound Hphys_record_lookup :=
  try wp_auto; rewrite decide_True; last exact bound; wp_pures;
  wp_apply (lemma _ _ _ phys_record _ with "Hphys_records"); [exact (proj1 bound)|exact Hphys_record_lookup|];
  iIntros "Hphys_records";
  iEval (rewrite overwrite_phys_record_after; last lia) in "Hphys_records"; try wp_auto.

Local Lemma wp_FASTRecover_leaf node_addr s :
  snapshot_is_leaf s -> node_readable s ->
  {{{ is_pkg_init pkg_id.fast ∗ node_ownership node_addr s }}}
    @! fast.FASTRecover #node_addr
  {{{ s', RET #(); node_ownership node_addr s' ∗
      ⌜node_readable s' /\ snapshot_is_leaf s' /\
        (ns_fields s').(fast.Node.SiblingPtr') = (ns_fields s).(fast.Node.SiblingPtr') /\
        first_phys_record_key s' = first_phys_record_key s /\
        valid_pairs null (ns_entries s') = valid_pairs null (ns_entries s) /\
        map record_pair (ns_entries s') = valid_pairs null (ns_entries s)⌝ }}}.
Proof.
  intros Hleaf Hread. unfold snapshot_is_leaf in Hleaf.
  destruct Hread as ((Hnn & Hcnt & Hsort) & Hroom & Hcap).
  wp_start as "Hs". iNamed "Hs". try wp_auto. iPersist "node".
  (* Find the sentinel, counting every physical entry. *)
  wp_bind (do_for _ _ _).
  iApply (wp_wand _ _ _ (fun v => ⌜v = execute_val⌝ ∗ sentinel_ptr ↦ (ns_fields s).(fast.Node.Cnt') ∗
       node_addr.[fast.Node.t,"Records"] ↦ (ns_fields s).(fast.Node.Records') ∗
       (ns_fields s).(fast.Node.Records') ↦* (ns_entries s ++
         fast.Record.mk (ns_sentinel_key s) null :: ns_unused s))%I
       with "[sentinel Hphys_records HRecords]").
  { iAssert (∃ (j : w64), "sentinel" ∷ sentinel_ptr ↦ j ∗
         "%Hj" ∷ ⌜0 ≤ sint.Z j ≤ Z.of_nat (length (ns_entries s))⌝)%I with "[sentinel]" as "Hfind".
    { iExists _. iFrame. iPureIntro. word. }
    wp_for "Hfind".
    assert (Hb : 0 ≤ sint.Z j < sint.Z (ns_fields s).(fast.Node.Records').(slice.len)) by lia.
    destruct (decide (sint.Z j = Z.of_nat (length (ns_entries s)))) as [He|Hlt].
    - assert (Hphys_record_lookup : (ns_entries s ++ fast.Record.mk (ns_sentinel_key s) null :: ns_unused s)
            !! Z.to_nat (sint.Z j) = Some (fast.Record.mk (ns_sentinel_key s) null)).
      { apply lookup_phys_record_after. lia. }
      scan_read wp_record_Ptr (fast.Record.mk (ns_sentinel_key s) null) Hb Hphys_record_lookup.
      simpl. try wp_pures. cleanup_bool_decide.
      assert (j = (ns_fields s).(fast.Node.Cnt')) as -> by word. by iFrame.
    - assert (Hidx : (Z.to_nat (sint.Z j) < length (ns_entries s))%nat) by lia.
      destruct (lookup_lt_is_Some_2 _ _ Hidx) as [phys_record Hr].
      have Hphys_record_lookup := lookup_app_l_Some _ (fast.Record.mk (ns_sentinel_key s) null :: ns_unused s) _ _ Hr.
      scan_read wp_record_Ptr phys_record Hb Hphys_record_lookup.
      rewrite bool_decide_false; last exact (Forall_lookup_1 _ _ _ _ Hnn Hr).
      wp_pures. cleanup_bool_decide. try wp_auto. wp_for_post. iFrame. iPureIntro. word. }
  iIntros (?) "(-> & sentinel & HRecords & Hphys_records)". try wp_auto.
  (* pre has been repaired. rem still contains the original physical records
     to be examined. Each removal transfers one physical record to unused. *)
  iAssert (∃ (pre rem unused : list fast.Record.t) (sk i endidx flag : w64),
    "i" ∷ i_ptr ↦ i ∗ "sentinel" ∷ sentinel_ptr ↦ endidx ∗
    "HFlag" ∷ node_addr.[fast.Node.t,"SearchDirFlag"] ↦ flag ∗
    "Hphys_records" ∷ (ns_fields s).(fast.Node.Records') ↦*
       (pre ++ rem ++ fast.Record.mk sk null :: unused) ∗
    "%Hi" ∷ ⌜sint.Z i = Z.of_nat (length pre)⌝ ∗
    "%Hend" ∷ ⌜sint.Z endidx = Z.of_nat (length pre + length rem)⌝ ∗
    "%Hfill" ∷ ⌜Z.of_nat (length pre + length rem + length unused) =
                    sint.Z (ns_fields s).(fast.Node.NodeCapacity')⌝ ∗
    "%Hclean" ∷ ⌜valid_pairs null pre = map record_pair pre⌝ ∗
    "%Hvalid" ∷ ⌜valid_pairs null (pre ++ rem) = valid_pairs null (ns_entries s)⌝ ∗
    "%Hptrs" ∷ ⌜Forall (fun phys_record => phys_record.(fast.Record.Ptr') ≠ null) (pre ++ rem)⌝ ∗
    "%Hfirst" ∷ ⌜first_phys_record_key_from_list (pre ++ rem) sk = first_phys_record_key s⌝)%I
    with "[i sentinel HFlag Hphys_records]" as "Hrepair".
  { iExists [], (ns_entries s), (ns_unused s), (ns_sentinel_key s), _, _, _.
    simpl. iFrame. iPureIntro. split_and!; done. }
  wp_for "Hrepair". wp_if_destruct.
  2: { assert (rem = []) as -> by (apply length_zero_iff_nil; word).
       rewrite !app_nil_r in Hfirst, Hvalid, Hptrs. simpl in *.
       try wp_auto. iApply ("HΦ" $! (updated_snapshot s pre unused sk endidx flag)).
       iSplitL; first (unfold node_ownership; simpl; iFrame; done).
       iPureIntro. rewrite /updated_snapshot /node_readable /snapshot_is_leaf /first_phys_record_key /=.
       rewrite Hleaf in Hsort |- *. rewrite -Hvalid in Hsort.
       split_and!; try done; try congruence; lia. }
  destruct rem as [|phys_record rem]; first (exfalso; simpl in *; word).
  assert (Hb : 0 ≤ sint.Z i < sint.Z (ns_fields s).(fast.Node.Records').(slice.len)) by (simpl in Hfill; lia).
  wp_if_join (fun v => ⌜v = execute_val⌝ ∗ leftPtr_ptr ↦ last_ptr null pre ∗
      i_ptr ↦ i ∗ node_addr.[fast.Node.t,"Records"] ↦ (ns_fields s).(fast.Node.Records') ∗
      (ns_fields s).(fast.Node.Records') ↦* (pre ++ phys_record :: rem ++ fast.Record.mk sk null :: unused))%I
      with "[leftPtr i HRecords Hphys_records]".
  - destruct (exists_last (l:=pre) ltac:(intro H; rewrite H /= in Hi; word)) as (xs & prev & ->).
    have Hidx : sint.Z (word.sub i (W64 1)) = Z.of_nat (length xs)
      by (rewrite length_app /= in Hi; word).
    assert (Hpb : 0 ≤ sint.Z (word.sub i (W64 1)) < sint.Z (ns_fields s).(fast.Node.Records').(slice.len)) by (rewrite length_app /= in Hi; lia).
    iEval (rewrite -app_assoc /=) in "Hphys_records".
    assert (Hp : (xs ++ prev :: phys_record :: rem ++ fast.Record.mk sk null :: unused)
        !! Z.to_nat (sint.Z (word.sub i (W64 1))) = Some prev) by (apply lookup_phys_record_after; lia).
    scan_read wp_record_Ptr prev Hpb Hp.
    rewrite /last_ptr last_snoc /= -app_assoc /=. iFrame. done.
  - assert (pre = []) as -> by (apply length_zero_iff_nil; word).
    rewrite /last_ptr /= Hleaf. iFrame. done.
  - iIntros (?) "(-> & leftPtr & i & HRecords & Hphys_records)". try wp_auto.
    assert (Hr : (pre ++ phys_record :: rem ++ fast.Record.mk sk null :: unused)
        !! Z.to_nat (sint.Z i) = Some phys_record) by (apply lookup_phys_record_after; lia).
    scan_read wp_record_Ptr phys_record Hb Hr.
    destruct (decide (phys_record.(fast.Record.Ptr') = last_ptr null pre)) as [Hdup|Hlive].
    + rewrite bool_decide_true; last done. try wp_auto.
      wp_if_join (fun v => ⌜v = execute_val⌝ ∗
        ∃ f : w64, node_addr.[fast.Node.t,"SearchDirFlag"] ↦ f)%I with "[HFlag]".
      { iFrame. done. } { iFrame. done. }
      iIntros (?) "(-> & %f & HFlag)". try wp_auto.
      wp_bind (do_for _ _ _).
      iApply (wp_wand _ _ _ (fun v => ⌜v = execute_val⌝ ∗
        node_addr.[fast.Node.t,"Records"] ↦ (ns_fields s).(fast.Node.Records') ∗
        sentinel_ptr ↦ endidx ∗ ∃ newsk : w64, (ns_fields s).(fast.Node.Records') ↦*
        (pre ++ rem ++ fast.Record.mk newsk null :: fast.Record.mk sk null :: unused))%I
        with "[HRecords sentinel j Hphys_records]").
      { (* The moving hole separates the records already copied from the suffix. *)
        iAssert (∃ (copied todo : list fast.Record.t) (hole : fast.Record.t) (j : w64),
          "j" ∷ j_ptr ↦ j ∗ "Hphys_records" ∷ (ns_fields s).(fast.Node.Records') ↦*
            (copied ++ hole :: todo ++ fast.Record.mk sk null :: unused) ∗
          "%Hcopied" ∷ ⌜copied ++ todo = pre ++ rem⌝ ∗
          "%Hj" ∷ ⌜sint.Z j = Z.of_nat (length copied)⌝)%I with "[j Hphys_records]" as "Hshift".
        { iExists pre,rem,phys_record,i. iFrame. done. }
        wp_for "Hshift".
        have Hlens := f_equal (@length _) Hcopied.
        rewrite !length_app in Hlens. simpl in Hend, Hfill.
        wp_if_destruct; last (exfalso; word).
        assert (Hjb : 0 ≤ sint.Z j < sint.Z (ns_fields s).(fast.Node.Records').(slice.len)) by lia.
        assert (Hnextb : 0 ≤ sint.Z (word.add j (W64 1)) < sint.Z (ns_fields s).(fast.Node.Records').(slice.len)) by word.
        assert (Hhole : (copied ++ hole :: todo ++ fast.Record.mk sk null :: unused)
            !! Z.to_nat (sint.Z j) = Some hole) by (apply lookup_phys_record_after; lia).
        destruct todo as [|next todo].
        - assert (word.add j (W64 1) = endidx) as Heq by (simpl in Hlens; word).
          rewrite bool_decide_true; last done. try wp_auto.
          write_at wp_record_set_Ptr hole Hjb Hhole.
          wp_apply wp_fast_fence. try iIntros "_". try wp_auto. rewrite decide_True; last exact Hjb.
          wp_pures. wp_apply wp_fast_flush. try iIntros "_". try wp_auto. wp_for_post.
          rewrite app_nil_r in Hcopied. subst copied. simpl. iEval (rewrite -app_assoc) in "Hphys_records".
          iFrame. done.
        - assert (word.add j (W64 1) ≠ endidx) as Hne by (simpl in Hlens; word).
          rewrite bool_decide_false; last done. try wp_auto.
          assert (Hnext : forall h, (copied ++ h :: next :: todo ++ fast.Record.mk sk null :: unused)
               !! Z.to_nat (sint.Z (word.add j (W64 1))) = Some next).
          { intros h. rewrite lookup_app_r; last word.
            replace (_ - _)%nat with 1%nat by word. done. }
          scan_read wp_record_Key next Hnextb (Hnext hole).
          write_at wp_record_set_Key hole Hjb Hhole.
          wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
          scan_read wp_record_Ptr next Hnextb (Hnext (fast.Record.mk next.(fast.Record.Key') hole.(fast.Record.Ptr'))).
          let newhole := constr:(fast.Record.mk next.(fast.Record.Key') hole.(fast.Record.Ptr')) in
          assert (Hmid : (copied ++ newhole :: next :: todo ++ fast.Record.mk sk null :: unused)
              !! Z.to_nat (sint.Z j) = Some newhole) by (apply lookup_phys_record_after; lia);
          write_at wp_record_set_Ptr newhole Hjb Hmid.
          wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
          wp_apply wp_fast_boundary. try iIntros (b) "_". try wp_auto.
          wp_if_join (fun v => ⌜v = execute_val⌝ ∗ j_ptr ↦ j ∗
              node_addr.[fast.Node.t,"Records"] ↦ (ns_fields s).(fast.Node.Records'))%I with "[j HRecords]".
          { try wp_auto. rewrite decide_True; last exact Hjb. wp_pures.
            wp_apply wp_fast_flush. try iIntros "_". try wp_auto. iFrame. done. }
          { iFrame. done. }
          iIntros (?) "(-> & j & HRecords)". try wp_auto. wp_for_post.
          iFrame "HRecords sentinel". iExists (copied ++ [next]), todo, next, _. rewrite -!app_assoc /=.
          destruct next. simpl. iFrame. iPureIntro. split; first done.
          rewrite length_app /=. word. }
      iIntros (?) "(-> & HRecords & sentinel & %newsk & Hphys_records)".
      try wp_auto. wp_for_post. iFrame "HRecords HLeftmost HCnt HCapacity HMutex HSibling HΦ".
      iExists pre,rem,(fast.Record.mk sk null :: unused),newsk,_,_,f. iFrame.
      iPureIntro. split_and!; try done.
      * simpl in Hend. word.
      * simpl in Hfill |- *. lia.
      * rewrite valid_pairs_append in Hvalid |- *. simpl in Hvalid.
        rewrite decide_True in Hvalid; last done. rewrite Hdup in Hvalid. by rewrite valid_pairs_append.
      * apply Forall_app in Hptrs as [Hp Hrs]. inversion Hrs; subst. by apply Forall_app.
      * destruct pre as [|a pre]; last done.
        simpl in Hptrs, Hdup. inversion Hptrs; subst. contradiction.
    + rewrite bool_decide_false; last done. try wp_auto. wp_for_post. iFrame "HRecords HLeftmost HCnt HCapacity HMutex HSibling HΦ".
      iExists (pre ++ [phys_record]),rem,unused,sk,_,endidx,flag.
      rewrite -!app_assoc /=. iFrame. iPureIntro. rewrite length_app /=.
      split_and!; try done; try (simpl in *; word).
      rewrite valid_pairs_append Hclean map_app /= decide_False //.
Qed.

(** ** Updating one leaf in the snapshot map *)

Local Lemma leaf_pairs_remove G node_addr s :
  G !! node_addr = Some s -> snapshot_is_leaf s ->
  valid_leaf_pairs G ≡ₚ valid_pairs null (ns_entries s) ++ valid_leaf_pairs (delete node_addr G).
Proof.
  intros Hs Hl. assert (Hp : map_to_list G ≡ₚ (node_addr,s) :: map_to_list (delete node_addr G))
    by (symmetry; by apply map_to_list_delete).
  unfold valid_leaf_pairs.
  set (collect := fun ns : node_snapshot => if decide (snapshot_is_leaf ns)
                              then valid_pairs null (ns_entries ns) else []).
  trans (concat (map collect (map snd ((node_addr,s) :: map_to_list (delete node_addr G))))).
  - induction Hp; simpl; [done|by apply Permutation_app_head|apply Permutation_app_swap_app|etrans; eassumption].
  - simpl. unfold collect at 1. by rewrite decide_True.
Qed.

(* Opening a leaf gives the remaining bindings as an ordinary list. A writer
   can replace the leaf once it accounts for that list in its new spec map. *)
Local Lemma open_leaf_for_write G M node_addr s :
  G !! node_addr = Some s -> snapshot_is_leaf s ->
  owns_valid_snapshot_map G M -∗
    node_ownership node_addr s ∗ ⌜node_readable s⌝ ∗
    ⌜valid_pairs null (ns_entries s) ++ valid_leaf_pairs (delete node_addr G) ≡ₚ map_to_list M⌝ ∗
    ⌜forall k p, M !! k = Some p -> (0 ≤ k < 2^64) /\ p ≠ null⌝ ∗
    ⌜forall k1 k2 p, M !! k1 = Some p -> M !! k2 = Some p -> k1 = k2⌝ ∗
    (∀ t M', node_ownership node_addr t -∗
       ⌜snapshot_is_leaf t /\ node_readable t /\
         (ns_fields t).(fast.Node.SiblingPtr') = (ns_fields s).(fast.Node.SiblingPtr') /\
         (valid_pairs null (ns_entries t) ++ valid_leaf_pairs (delete node_addr G) ≡ₚ map_to_list M') /\
         (forall k p, M' !! k = Some p -> (0 ≤ k < 2^64) /\ p ≠ null) /\
         (forall k1 k2 p, M' !! k1 = Some p -> M' !! k2 = Some p -> k1 = k2)⌝ -∗
       owns_valid_snapshot_map (<[node_addr:=t]>G) M').
Proof.
  intros Hs Hleaf. iIntros "[%Hwf HG]".
  destruct Hwf as ((Hlinks & Hkeys & Hmap & Hrange & Hinj) & Hread).
  iDestruct (big_sepM_insert_acc with "HG") as "[$ Hclose]"; first exact Hs.
  iSplit. { iPureIntro. exact (Hread node_addr s Hs). } iSplit.
  { iPureIntro. rewrite -Hmap. trans (valid_leaf_pairs G); first by symmetry; apply leaf_pairs_remove.
    symmetry. apply map_to_list_to_map. exact Hkeys. }
  iSplit; first done. iSplit; first done. iIntros (t M') "Ht %Hnew".
  destruct Hnew as (Hlt & Hrt & Hsib & Hp & Hrange' & Hinj').
  iSplit; last by iApply "Hclose".
  iPureIntro.
  assert (Hwhole : valid_leaf_pairs (<[node_addr:=t]>G) ≡ₚ valid_pairs null (ns_entries t) ++
      valid_leaf_pairs (delete node_addr (<[node_addr:=t]>G))) by (apply leaf_pairs_remove; [apply lookup_insert_eq|done]).
  rewrite delete_insert_eq in Hwhole.
  have Hperm : valid_leaf_pairs (<[node_addr:=t]>G) ≡ₚ map_to_list M' by (trans (valid_pairs null (ns_entries t) ++ valid_leaf_pairs (delete node_addr G)); done).
  assert (Hdom : forall other_node_addr, is_Some (G !! other_node_addr) -> is_Some ((<[node_addr:=t]>G) !! other_node_addr)).
  { intros other_node_addr Ha. destruct (decide (other_node_addr=node_addr)) as [->|Hne].
    - exists t. apply lookup_insert_eq.
    - rewrite lookup_insert_ne; [exact Ha|congruence]. }
  split_and!.
  - intros other_node_addr u Hu. destruct (decide (other_node_addr=node_addr)) as [->|Hmn].
    + rewrite lookup_insert_eq in Hu. injection Hu as <-. rewrite Hsib.
      destruct (Hlinks _ _ Hs) as [Hn Hlink]. split; first done. destruct Hlink; auto.
    + rewrite lookup_insert_ne in Hu; last congruence.
      destruct (Hlinks _ _ Hu) as [Hm Hlink]. split; first done. destruct Hlink; auto.
  - rewrite (Permutation_map fst Hperm). apply NoDup_fst_map_to_list.
  - unfold decode_snapshot_map_to_key_map. symmetry. apply list_to_map_flip. by symmetry.
  - exact Hrange'.
  - exact Hinj'.
  - intros other_node_addr u Hu. destruct (decide (other_node_addr=node_addr)) as [->|Hmn].
    + rewrite lookup_insert_eq in Hu. naive_solver.
    + rewrite lookup_insert_ne in Hu; last congruence. by apply (Hread other_node_addr).
Qed.

Local Lemma spec_map_ptrs_unique (M : key_to_value_ptr_map) :
  (forall k1 k2 p, M !! k1 = Some p -> M !! k2 = Some p -> k1 = k2) ->
  NoDup (map snd (map_to_list M)).
Proof.
  intros Hi. apply NoDup_fmap_2_strong.
  - intros [k p] [j q] H1 H2 He. simpl in He. subst q.
    apply elem_of_map_to_list in H1, H2. f_equal. eauto.
  - apply NoDup_map_to_list.
Qed.

Local Lemma valid_pairs_distinct left phys_records :
  NoDup (map fast.Record.Ptr' phys_records) -> left ∉ map fast.Record.Ptr' phys_records ->
  valid_pairs left phys_records = map (fun phys_record => (uint.Z phys_record.(fast.Record.Key'),phys_record.(fast.Record.Ptr'))) phys_records.
Proof.
  revert left. induction phys_records as [|phys_record phys_records IH]; intros left Hnd Hleft; first done.
  apply stdpp.list_relations.list.NoDup_cons in Hnd as [Hr Hnd]. simpl in Hleft |- *.
  rewrite decide_False; first by rewrite IH. intros E. apply Hleft. rewrite <-E. by left.
Qed.

Local Lemma inserted_spec_values M key ptr :
  search_spec M key = None -> non_null_ptr_not_in_map M ptr ->
  (forall k p, M !! k = Some p -> (0 ≤ k < 2^64) /\ p ≠ null) ->
  (forall k1 k2 p, M !! k1 = Some p -> M !! k2 = Some p -> k1 = k2) ->
  (forall k p, insert_spec M key ptr !! k = Some p -> (0 ≤ k < 2^64) /\ p ≠ null) /\
  (forall k1 k2 p, insert_spec M key ptr !! k1 = Some p ->
     insert_spec M key ptr !! k2 = Some p -> k1 = k2).
Proof.
  intros _ [Hp Hfresh] Hr Hi. unfold insert_spec. split.
  - intros k p. rewrite lookup_insert_Some. intros [[Ek Ep]|[? Hl]]; last by eapply Hr. subst k p.
    split; [word|done].
  - intros k j p. rewrite !lookup_insert_Some. intros [[Ek Ep]|[? Hk]] [[E1 E2]|[? Hj]].
    + congruence.
    + subst p. by destruct (Hfresh _ Hj).
    + subst p. by destruct (Hfresh _ Hk).
    + eauto.
Qed.

Local Lemma deleted_spec_values M key :
  (forall k p, M !! k = Some p -> (0 ≤ k < 2^64) /\ p ≠ null) ->
  (forall k1 k2 p, M !! k1 = Some p -> M !! k2 = Some p -> k1 = k2) ->
  (forall k p, delete_spec M key !! k = Some p -> (0 ≤ k < 2^64) /\ p ≠ null) /\
  (forall k1 k2 p, delete_spec M key !! k1 = Some p ->
     delete_spec M key !! k2 = Some p -> k1 = k2).
Proof.
  intros Hr Hi. unfold delete_spec. split.
  - intros k p H. apply lookup_delete_Some in H as [_ H]. eauto.
  - intros k j p H1 H2. apply lookup_delete_Some in H1,H2. naive_solver.
Qed.

(* A physically compact leaf can be decoded directly when its records are
   exactly the spec bindings belonging to that leaf. *)
Local Lemma compact_leaf_pairs (phys_records : list fast.Record.t) rest (M : key_to_value_ptr_map) :
  map record_pair phys_records ++ rest ≡ₚ map_to_list M ->
  (forall k p, M !! k = Some p -> (0 ≤ k < 2^64) /\ p ≠ null) ->
  (forall k1 k2 p, M !! k1 = Some p -> M !! k2 = Some p -> k1 = k2) ->
  Forall (fun phys_record => phys_record.(fast.Record.Ptr') ≠ null) phys_records /\
  valid_pairs null phys_records = map record_pair phys_records.
Proof.
  intros Hp Hr Hi.
  assert (Hnn : Forall (fun phys_record => phys_record.(fast.Record.Ptr') ≠ null) phys_records).
  { apply stdpp.list_relations.list.Forall_forall. intros phys_record H.
    apply (Hr (uint.Z phys_record.(fast.Record.Key'))). apply elem_of_map_to_list.
    rewrite -Hp. apply elem_of_app. left. by apply (list_elem_of_fmap_2 record_pair). }
  split; first done. apply valid_pairs_distinct.
  - pose proof (spec_map_ptrs_unique M Hi) as Hnd.
    rewrite -(Permutation_map snd Hp) map_app in Hnd. apply stdpp.list_relations.list.NoDup_app in Hnd as [Hnd _].
    by rewrite map_map in Hnd.
  - intros (phys_record & E & Hr')%list_elem_of_fmap.
    pose proof (proj1 (stdpp.list_relations.list.Forall_forall _ _) Hnn phys_record Hr'). congruence.
Qed.

Local Lemma sorted_remove_pair (pre post : list (Z * loc)) r :
  StronglySorted (fun a b => a.1 < b.1) (pre ++ r :: post) ->
  StronglySorted (fun a b => a.1 < b.1) (pre ++ post).
Proof.
  rewrite !StronglySorted_app StronglySorted_cons. intros (Hlt & Hpre & _ & Hpost).
  split_and!; try done. intros a b Ha Hb. apply Hlt; first done. by right.
Qed.

Local Lemma delete_leaf_permutation (pre post : list fast.Record.t) phys_record rest M :
  map record_pair (pre ++ phys_record :: post) ++ rest ≡ₚ map_to_list M ->
  map record_pair (pre ++ post) ++ rest ≡ₚ
      map_to_list (delete_spec M phys_record.(fast.Record.Key')).
Proof.
  rewrite !map_app /= -!app_assoc. intros Hp.
  assert (Hp' : record_pair phys_record :: map record_pair pre ++ map record_pair post ++ rest ≡ₚ map_to_list M).
  { trans (map record_pair pre ++ record_pair phys_record :: map record_pair post ++ rest); last exact Hp.
    apply Permutation_middle. }
  assert (Hkey : M !! uint.Z phys_record.(fast.Record.Key') = Some phys_record.(fast.Record.Ptr')).
  { apply elem_of_map_to_list. change (record_pair phys_record ∈ map_to_list M). rewrite -Hp'. by left. }
  apply (Permutation_cons_inv (a:=record_pair phys_record)).
  trans (map_to_list M); first exact Hp'.
  symmetry. by apply map_to_list_delete.
Qed.

Local Lemma insert_leaf_permutation (pre post : list fast.Record.t) key ptr rest M :
  search_spec M key = None ->
  map record_pair (pre ++ post) ++ rest ≡ₚ map_to_list M ->
  map record_pair (pre ++ fast.Record.mk key ptr :: post) ++ rest ≡ₚ
      map_to_list (insert_spec M key ptr).
Proof.
  intros Hkey. rewrite !map_app /= -!app_assoc. intros Hp.
  unfold insert_spec. rewrite map_to_list_insert; last done.
  trans ((uint.Z key,ptr) :: map record_pair pre ++ map record_pair post ++ rest).
  - symmetry. apply Permutation_middle.
  - by constructor.
Qed.

Local Lemma insert_path_head G node_addr key :
  insert_has_finite_leaf_path G node_addr key ->
  node_addr_is_leaf G node_addr /\
  forall next_node_addr, insert_redirect_to_sibling G node_addr key = Some next_node_addr -> insert_has_finite_leaf_path G next_node_addr key.
Proof.
  intros (visited_node_addrs & Hpath & Hl). inversion Hpath; subst; split; try (apply Hl; by left).
  - congruence.
  - intros next_node_addr Hx. assert (next_node_addr = sibling_node_addr) as -> by congruence. exists remaining_node_addrs. split; first done.
    intros path_node_addr Hm. apply Hl. by right.
Qed.

Local Lemma insert_path_after_repair G node_addr s t key start_node_addr :
  G !! node_addr = Some s -> snapshot_is_leaf t ->
  (ns_fields t).(fast.Node.SiblingPtr') = (ns_fields s).(fast.Node.SiblingPtr') ->
  first_phys_record_key t = first_phys_record_key s ->
  (forall path_node_addr, insert_redirect_to_sibling (<[node_addr:=t]>G) path_node_addr key = insert_redirect_to_sibling G path_node_addr key) /\
  (insert_has_finite_leaf_path G start_node_addr key -> insert_has_finite_leaf_path (<[node_addr:=t]>G) start_node_addr key).
Proof.
  intros Hs Hl Hsib Hfirst.
  assert (Hnext : forall sibling_node_addr, (match (<[node_addr:=t]>G) !! sibling_node_addr with
      | Some u => if decide (uint.Z (first_phys_record_key u) < uint.Z key) then Some sibling_node_addr else None
      | None => None end) =
      (match G !! sibling_node_addr with
      | Some u => if decide (uint.Z (first_phys_record_key u) < uint.Z key) then Some sibling_node_addr else None
      | None => None end)).
  { intros sibling_node_addr. destruct (decide (sibling_node_addr=node_addr)) as [->|Hdiff].
    - by rewrite lookup_insert_eq Hs Hfirst.
    - rewrite lookup_insert_ne; [done|congruence]. }
  assert (Hr : forall path_node_addr, insert_redirect_to_sibling (<[node_addr:=t]>G) path_node_addr key = insert_redirect_to_sibling G path_node_addr key).
  { intros path_node_addr. unfold insert_redirect_to_sibling. destruct (decide (path_node_addr=node_addr)) as [->|Hdiff].
    - rewrite lookup_insert_eq Hs Hsib. apply Hnext.
    - rewrite lookup_insert_ne; last congruence. destruct (G !! path_node_addr) eqn:Ex; rewrite ?Ex; [apply Hnext|done]. }
  split; first done. intros (visited_node_addrs & Hp & Hleaves). exists visited_node_addrs. split.
  - clear Hleaves. induction Hp.
    + apply insert_path_stop. by rewrite Hr.
    + eapply insert_path_redirect; [rewrite Hr; eassumption|exact IHHp].
  - intros path_node_addr Hx. destruct (decide (path_node_addr=node_addr)) as [->|Hdiff].
    + exists t. rewrite lookup_insert_eq //.
    + destruct (Hleaves _ Hx) as [u [Hu Hlu]]. exists u. rewrite lookup_insert_ne; [auto|congruence].
Qed.

Local Lemma sorted_insert_between (pre post : list fast.Record.t) key ptr :
  StronglySorted (fun a b : Z * loc => a.1 < b.1) (map record_pair (pre ++ post)) ->
  Forall (fun phys_record => uint.Z phys_record.(fast.Record.Key') < uint.Z key) pre ->
  Forall (fun phys_record => uint.Z key < uint.Z phys_record.(fast.Record.Key')) post ->
  StronglySorted (fun a b : Z * loc => a.1 < b.1)
    (map record_pair (pre ++ fast.Record.mk key ptr :: post)).
Proof.
  rewrite !map_app /= !StronglySorted_app. intros (Hab & Ha & Hb) Hpre Hpost.
  split_and!; try done.
  - intros a b H1 H2. apply elem_of_cons in H2 as [->|H2]; last by apply Hab.
    apply list_elem_of_fmap in H1 as [phys_record [-> Hin]].
    exact (proj1 (stdpp.list_relations.list.Forall_forall _ _) Hpre phys_record Hin).
  - apply StronglySorted_cons. split; last done.
    apply stdpp.list_relations.list.Forall_forall. intros b H2.
    apply list_elem_of_fmap in H2 as [phys_record [-> Hin]].
    exact (proj1 (stdpp.list_relations.list.Forall_forall _ _) Hpost phys_record Hin).
Qed.

(** ** Contracts for the three Go calls *)

(* Read each triple from top to bottom. The first {{{ ... }}} gives the
   resources and facts needed before the call. After the call, RET names
   the returned value and the rest describes the resulting state. An
   existential G' lets an update change the physical layout while still
   specifying exactly which spec map it must represent. Each Abort
   leaves the corresponding contract unproved. *)

(** *** Insert a previously absent key *)

(* The caller establishes key absence, non_null_ptr_not_in_map M ptr,
   and the existence of a complete finite path through leaves. A true result
   adds the binding. A false result preserves M. *)
Lemma wp_FASTInsert
    (node_addr : loc) (G : node_addr_to_snapshot_map) (M : key_to_value_ptr_map)
    (key : w64) (ptr : loc) :
  search_spec M key = None ->
  non_null_ptr_not_in_map M ptr ->
  {{{ is_pkg_init pkg_id.fast ∗ owns_valid_snapshot_map G M ∗
      ⌜insert_has_finite_leaf_path G node_addr key⌝ }}}
    @! fast.FASTInsert #node_addr #key #ptr
  {{{ (ok : bool), RET #ok;
      ∃ G', owns_valid_snapshot_map G' (if ok then insert_spec M key ptr else M) }}}.
Proof.
  (* Prove that lazy repair preserves M. Follow sibling redirects,
     then prove the spec map update at the destination leaf. *)
  intros Habs Hfresh. iIntros (Φ) "Hpre HΦ". iLöb as "IH" forall (node_addr G Φ).
  iDestruct "Hpre" as "(#Hinit & Hstate & %Hroute)".
  destruct (insert_path_head _ _ _ Hroute) as [[s [Hs Hleaf]] Htail].
  iDestruct (open_leaf_for_write _ _ _ _ Hs Hleaf with "Hstate") as
    "(Hs & %Hread & %Hperm & %Hrange & %Hinj & Hclose)".
  iNamed "Hs". iDestruct "HMutex" as "#Hlock".
  wp_func_call. wp_call. try wp_auto. iPersist "node key ptr".
  wp_apply (wp_Mutex__Lock with "[$Hlock]") as "[Hlocked _]". try wp_auto.
  wp_apply (wp_FASTRecover_leaf node_addr s Hleaf Hread with "[$HLeftmost $HSibling $HRecords $HCnt $HCapacity $HFlag $Hphys_records $Hlock]").
  { done. }
  iIntros (t) "[Ht %Hrepair]".
  destruct Hrepair as (Hrt & Hlt & Hsib & Hfirst & Hdecode & Hcompact).
  iNamed "Ht". try wp_auto.
  (* Repair preserves the first physical key, so the same sibling path is available in G1. *)
  set (G1 := <[node_addr:=t]>G).
  assert (Ht : G1 !! node_addr = Some t) by apply lookup_insert_eq.
  iAssert (owns_valid_snapshot_map G1 M) with "[Hclose HLeftmost HSibling HRecords HCnt HCapacity HFlag Hphys_records HMutex]" as "Hstate".
  { iApply ("Hclose" with "[-]"). { iFrame. done. }
    iPureIntro. split_and!; try done. by rewrite Hdecode. }
  iDestruct "Hstate" as "[%Hwf HG]".
  destruct Hwf as [Hglobal Hreads].
  pose proof (proj1 Hglobal _ _ Ht) as [_ Hlink].
  wp_if_join (fun v =>
      (⌜v = execute_val⌝ ∗ own_Mutex node_addr.[fast.Node.t,"Lock"] ∗ snapshot_map_ownership G1) ∨
      (∃ (ok : bool) G', ⌜v = return_val #ok⌝ ∗ owns_valid_snapshot_map G'
          (if ok then insert_spec M key ptr else M)))%I with "[HG Hlocked IH sibling]".
  - iLeft. iFrame. done.
  - destruct Hlink as [Hnil|[u Hu]]; first contradiction.
    wp_bind (![go.uint64] (StructFieldRef fast.Record _ _))%E.
    iApply (wp_first_phys_record_key _ _ _ Hu (Hreads _ _ Hu) with "HG").
    iNext. iIntros "HG". try wp_auto.
    destruct (decide (uint.Z (first_phys_record_key u) < uint.Z key)) as [Hgo|Hstop].
    + rewrite bool_decide_true; last word. try wp_auto.
      wp_apply (wp_Mutex__Unlock with "[$Hlock $Hlocked]"); first done. try wp_auto.
      destruct (insert_path_after_repair G node_addr s t key (ns_fields t).(fast.Node.SiblingPtr')
                   Hs Hlt Hsib Hfirst) as [Hredirect Hroute'].
      assert (Hnext : insert_redirect_to_sibling G1 node_addr key = Some (ns_fields t).(fast.Node.SiblingPtr')).
      { unfold insert_redirect_to_sibling. by rewrite Ht Hu decide_True. }
      rewrite Hredirect in Hnext.
      wp_bind (@! fast.FASTInsert _ _ _)%E.
      iApply ("IH" with "[HG]").
      { iFrame "#". iSplitL; last (iPureIntro; exact (Hroute' (Htail _ Hnext))). iFrame. iPureIntro. by split. }
      iNext. iIntros (ok) "(%G' & HG')". try wp_auto. iRight. iExists ok,G'. iFrame. done.
    + rewrite bool_decide_false; last word. try wp_auto. iLeft. iFrame. done.
  - iIntros (v) "Hbranch". iDestruct "Hbranch" as "[(-> & Hlocked & HG)|(%ok & %G' & -> & HG')]".
    2: { try wp_auto. iApply "HΦ". by iExists G'. }
    iAssert (owns_valid_snapshot_map G1 M) with "[HG]" as "Hstate". { iFrame. iPureIntro. by split. }
    iDestruct (open_leaf_for_write _ _ _ _ Ht Hlt with "Hstate") as
      "(Ht & _ & %Hperm1 & _ & _ & Hclose)".
    iNamed "Ht". try wp_auto.
    wp_if_destruct.
    2: { wp_apply (wp_Mutex__Unlock with "[$Hlock $Hlocked]"); first done.
         try wp_auto. iApply "HΦ". iExists (<[node_addr:=t]>G1). iApply ("Hclose" with "[-]").
         { iFrame. done. } iPureIntro. by split_and!. }
    destruct Hrt as ((Hnn & Hcnt & Hsort) & Hroom & Hcap).
    unfold snapshot_is_leaf in Hlt. rewrite Hlt Hdecode -Hcompact in Hsort.
    rewrite Hdecode -Hcompact in Hperm1.
    destruct (ns_unused t) as [|next unused] eqn:Eunused; first (simpl in Hroom; word).
    set (cnt := (ns_fields t).(fast.Node.Cnt')) in *.
    set (sl := (ns_fields t).(fast.Node.Records')) in *.
    set (phys_records := ns_entries t) in *.
    set (sent := fast.Record.mk (ns_sentinel_key t) null).
    set (sent' := fast.Record.mk next.(fast.Record.Key') null).
    assert (Hb : 0 ≤ sint.Z cnt < sint.Z sl.(slice.len)) by word.
    assert (Hnexti : sint.Z (word.add cnt (W64 1)) = sint.Z cnt + 1) by word.
    assert (Hb' : 0 ≤ sint.Z (word.add cnt (W64 1)) < sint.Z sl.(slice.len)) by word.
    wp_if_join (fun v => ⌜v = execute_val⌝ ∗ ∃ flag : w64,
                   node_addr.[fast.Node.t,"SearchDirFlag"] ↦ flag)%I with "[HFlag]".
    { iFrame. done. } { iFrame. done. }
    iIntros (?) "(-> & %flag & HFlag)". try wp_auto.
    have Hsent : (phys_records ++ sent :: next :: unused) !! Z.to_nat (sint.Z cnt) = Some sent
      by (apply lookup_phys_record_after; lia).
    scan_read wp_record_Ptr sent Hb Hsent.
    assert (Enext : phys_records ++ sent :: next :: unused = (phys_records ++ [sent]) ++ next :: unused)
      by rewrite -app_assoc //.
    iEval (rewrite Enext) in "Hphys_records".
    have Hnext : ((phys_records ++ [sent]) ++ next :: unused) !! Z.to_nat (sint.Z (word.add cnt (W64 1))) = Some next
      by (apply lookup_phys_record_after; rewrite length_app /=; lia).
    have Hcnt1 : Z.to_nat (sint.Z (word.add cnt (W64 1))) = length (phys_records ++ [sent])
      by (rewrite length_app /=; lia).
    write_at wp_record_set_Ptr next Hb' Hnext.
    iEval (rewrite -app_assoc /=) in "Hphys_records".
    wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
    wp_apply wp_fast_boundary. try iIntros (b) "_". try wp_auto.
    wp_if_join (fun v => ⌜v = execute_val⌝ ∗ node_addr.[fast.Node.t,"Cnt"] ↦ cnt ∗
       node_addr.[fast.Node.t,"Records"] ↦ sl)%I with "[HCnt HRecords]".
    { rewrite decide_True; last exact Hb'. wp_pures. wp_apply wp_fast_flush.
      try iIntros "_". try wp_auto. iFrame. done. }
    { iFrame. done. }
    iIntros (?) "(-> & HCnt & HRecords)". try wp_auto.
    (* The loop moves a hole left. The suffix has already shifted right by one physical record,
       and every key in it is larger than the new key. *)
    wp_bind (do_for _ _ _).
    iApply (wp_wand _ _ _ (fun v => ⌜v = execute_val⌝ ∗
       node_addr.[fast.Node.t,"Records"] ↦ sl ∗
       ((inserted_ptr ↦ true ∗ ∃ pre post,
           sl ↦* ((pre ++ fast.Record.mk key ptr :: post) ++ sent' :: unused) ∗
           ⌜phys_records = pre ++ post /\ Forall (fun phys_record => uint.Z phys_record.(fast.Record.Key') < uint.Z key) pre /\
               Forall (fun phys_record => uint.Z key < uint.Z phys_record.(fast.Record.Key')) post⌝) ∨
        (inserted_ptr ↦ false ∗ ∃ hole, sl ↦* (hole :: phys_records ++ sent' :: unused) ∗
           ⌜Forall (fun phys_record => uint.Z key < uint.Z phys_record.(fast.Record.Key')) phys_records⌝)))%I
       with "[HRecords Hphys_records i inserted]").
    { iAssert (∃ (i : w64) (pre post : list fast.Record.t) (hole : fast.Record.t),
         "i" ∷ i_ptr ↦ i ∗ "inserted" ∷ inserted_ptr ↦ false ∗
         "Hphys_records" ∷ sl ↦* (pre ++ hole :: post ++ sent' :: unused) ∗
         "%Hsplit" ∷ ⌜phys_records = pre ++ post⌝ ∗
         "%Hi" ∷ ⌜(sint.Z i + 1 = Z.of_nat (length pre))%Z⌝ ∗
         "%Hlow" ∷ ⌜-1 ≤ sint.Z i⌝ ∗
         "%Hpost" ∷ ⌜Forall (fun phys_record => uint.Z key < uint.Z phys_record.(fast.Record.Key')) post⌝)%I
         with "[Hphys_records i inserted]" as "Hshift".
      { iExists (word.sub cnt (W64 1)),phys_records,[],sent. iFrame. iPureIntro. rewrite app_nil_r. split_and!; try done; try word; constructor. }
      wp_for "Hshift". wp_if_destruct.
      - assert (Hne : pre ≠ []) by (intro E; subst pre; simpl in Hi; word).
        destruct (exists_last (l:=pre) Hne) as (xs & phys_record & ->).
        have Hlen := f_equal (@length _) Hsplit. rewrite !length_app /= in Hlen Hi.
        assert (Hib : 0 ≤ sint.Z i < sint.Z sl.(slice.len)) by lia.
        assert (Hi1 : sint.Z (word.add i (W64 1)) = sint.Z i + 1) by word.
        assert (Hib' : 0 ≤ sint.Z (word.add i (W64 1)) < sint.Z sl.(slice.len)) by lia.
        assert (Hi' : Z.to_nat (sint.Z (word.add i (W64 1))) = length (xs ++ [phys_record]))
          by (rewrite length_app /=; lia).
        assert (Hcurrent : forall h, ((xs ++ [phys_record]) ++ h :: post ++ sent' :: unused)
             !! Z.to_nat (sint.Z i) = Some phys_record).
        { intros h. rewrite -app_assoc /=. apply lookup_phys_record_after. lia. }
        assert (Hhole : forall h, ((xs ++ [phys_record]) ++ h :: post ++ sent' :: unused)
             !! Z.to_nat (sint.Z (word.add i (W64 1))) = Some h)
          by (intros h; apply lookup_phys_record_after; exact Hi').
        scan_read wp_record_Key phys_record Hib (Hcurrent hole).
        wp_if_destruct.
        + scan_read wp_record_Ptr phys_record Hib (Hcurrent hole).
          write_at wp_record_set_Ptr hole Hib' (Hhole hole).
          wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
          set (mid := fast.Record.mk hole.(fast.Record.Key') phys_record.(fast.Record.Ptr')).
          scan_read wp_record_Key phys_record Hib (Hcurrent mid).
          write_at wp_record_set_Key mid Hib' (Hhole mid).
          wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
          wp_apply wp_fast_boundary. try iIntros (crosses) "_". try wp_auto.
          wp_if_join (fun v => ⌜v = execute_val⌝ ∗ i_ptr ↦ i ∗
               node_addr.[fast.Node.t,"Records"] ↦ sl)%I with "[i HRecords]".
          { rewrite decide_True; last exact Hib'. wp_pures. wp_apply wp_fast_flush.
            try iIntros "_". try wp_auto. iFrame. done. }
          { iFrame. done. }
          iIntros (?) "(-> & i & HRecords)". try wp_auto. wp_for_post. iFrame "HRecords".
          iExists _,xs,(phys_record :: post),phys_record. iFrame. iSplitL "Hphys_records".
          { iExactEq "Hphys_records". f_equal. rewrite -app_assoc /=. by destruct phys_record. }
          iPureIntro. rewrite -app_assoc /= in Hsplit. split_and!; try done; try word.
          constructor; [word|done].
        + assert (Hrsm : uint.Z phys_record.(fast.Record.Key') < uint.Z key).
          { assert (Hpresent : M !! uint.Z phys_record.(fast.Record.Key') = Some phys_record.(fast.Record.Ptr')).
            { apply elem_of_map_to_list. change (record_pair phys_record ∈ map_to_list M).
              rewrite -Hperm1. apply elem_of_app. left. apply list_elem_of_fmap_2.
              rewrite Hsplit -app_assoc /=. apply elem_of_app. right. by left. }
            unfold search_spec in Habs. destruct (decide (uint.Z phys_record.(fast.Record.Key') = uint.Z key)) as [E|E]; last word.
            rewrite E Habs in Hpresent. discriminate. }
          assert (Hpre : Forall (fun a => uint.Z a.(fast.Record.Key') < uint.Z key) (xs ++ [phys_record])).
          { rewrite Hsplit -app_assoc /= map_app /= StronglySorted_app in Hsort.
            destruct Hsort as (Hcross & _ & _). apply stdpp.list_relations.list.Forall_forall.
            intros a Ha. apply elem_of_app in Ha as [Ha|Ha].
            - have E := Hcross (record_pair a) (record_pair phys_record) (list_elem_of_fmap_2 record_pair _ _ Ha)
                  ltac:(by left). unfold record_pair in E. simpl in E. lia.
            - apply elem_of_cons in Ha as [->|Ha]; [done|inversion Ha]. }
          scan_read wp_record_Ptr phys_record Hib (Hcurrent hole).
          write_at wp_record_set_Ptr hole Hib' (Hhole hole).
          wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
          set (mid := fast.Record.mk hole.(fast.Record.Key') phys_record.(fast.Record.Ptr')).
          write_at wp_record_set_Key mid Hib' (Hhole mid).
          wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
          set (mid' := fast.Record.mk key phys_record.(fast.Record.Ptr')).
          write_at wp_record_set_Ptr mid' Hib' (Hhole mid').
          rewrite decide_True; last exact Hib'. wp_pures. wp_apply wp_fast_flush.
          try iIntros "_". try wp_auto. wp_for_post.
          iFrame "HRecords". iSplit; first done. iLeft. iFrame "inserted".
          iExists (xs ++ [phys_record]),post. iSplitL "Hphys_records".
          { iExactEq "Hphys_records". f_equal. by rewrite -!app_assoc /=. }
          iPureIntro. by split_and!.
      - assert (E : pre = []) by (apply length_zero_iff_nil; word). subst pre.
        simpl in Hsplit. subst post. iFrame "HRecords". iSplit; first done.
        iRight. iFrame "inserted". iExists hole. iFrame. done. }
    iIntros (?) "(-> & HRecords & Hloop)". try wp_auto.
    wp_bind (If _ _ _).
    iApply (wp_wand _ _ _ (fun v => ⌜v = execute_val⌝ ∗
       node_addr.[fast.Node.t,"Records"] ↦ sl ∗ node_addr.[fast.Node.t,"LeftmostPtr"] ↦ (ns_fields t).(fast.Node.LeftmostPtr') ∗
       ∃ pre post, sl ↦* ((pre ++ fast.Record.mk key ptr :: post) ++ sent' :: unused) ∗
           ⌜phys_records = pre ++ post /\ Forall (fun phys_record => uint.Z phys_record.(fast.Record.Key') < uint.Z key) pre /\
               Forall (fun phys_record => uint.Z key < uint.Z phys_record.(fast.Record.Key')) post⌝)%I
       with "[Hloop HRecords HLeftmost]").
    { iDestruct "Hloop" as "[(inserted & %pre & %post & Hphys_records & %Hsplit)|(inserted & %hole & Hphys_records & %Hpost)]".
      - try wp_auto. iFrame "HRecords HLeftmost". iSplit; first done. iExists pre,post. by iFrame.
      - try wp_auto. assert (H0 : 0 ≤ 0 < sint.Z sl.(slice.len)) by lia.
        rewrite decide_True; last exact H0. wp_pures.
        wp_apply (wp_record_set_Ptr _ _ 0 hole _ with "Hphys_records"); [lia|done|].
        iIntros "Hphys_records". simpl. try wp_auto.
        wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
        rewrite decide_True; last exact H0. wp_pures.
        wp_apply (wp_record_set_Key _ _ 0 (fast.Record.mk hole.(fast.Record.Key') (ns_fields t).(fast.Node.LeftmostPtr'))
          _ with "Hphys_records"); [lia|done|]. iIntros "Hphys_records". simpl. try wp_auto.
        wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
        rewrite decide_True; last exact H0. wp_pures.
        wp_apply (wp_record_set_Ptr _ _ 0 (fast.Record.mk key (ns_fields t).(fast.Node.LeftmostPtr'))
          _ with "Hphys_records"); [lia|done|]. iIntros "Hphys_records". simpl. try wp_auto.
        rewrite decide_True; last exact H0. wp_pures. wp_apply wp_fast_flush.
        try iIntros "_". try wp_auto. iFrame "HRecords HLeftmost". iSplit; first done.
        iExists [],phys_records. simpl. iFrame. iPureIntro. split_and!; try done; constructor. }
    iIntros (?) "(-> & HRecords & HLeftmost & %pre & %post & Hphys_records & %E & %Hpre & %Hpost)".
    try wp_auto. wp_apply (wp_Mutex__Unlock with "[$Hlock $Hlocked]"); first done. try wp_auto.
    set (new := updated_snapshot t (pre ++ fast.Record.mk key ptr :: post) unused next.(fast.Record.Key')
                             (word.add cnt (W64 1)) flag).
    iApply "HΦ". iExists (<[node_addr:=new]>G1). iApply ("Hclose" with "[-]").
    { unfold node_ownership,new,updated_snapshot. simpl. iFrame. done. }
    assert (Hp : map record_pair (pre ++ fast.Record.mk key ptr :: post) ++ valid_leaf_pairs (delete node_addr G1)
                 ≡ₚ map_to_list (insert_spec M key ptr)).
    { apply insert_leaf_permutation; first done. by rewrite -E. }
    destruct (inserted_spec_values _ _ _ Habs Hfresh Hrange Hinj) as [Hrange' Hinj'].
    destruct (compact_leaf_pairs _ _ _ Hp Hrange' Hinj') as [Hnn' Hvalid'].
    rewrite E in Hsort.
    assert (Hsorted : StronglySorted (fun a b : Z * loc => a.1 < b.1)
                (map record_pair (pre ++ fast.Record.mk key ptr :: post))) by (apply sorted_insert_between; done).
    have Hlen := f_equal (@length _) E. rewrite length_app in Hlen.
    iPureIntro. unfold new,updated_snapshot,node_readable,snapshot_is_leaf; simpl.
    rewrite Hlt Hvalid'. split_and!; try done.
    all: rewrite ?length_app /=; simpl in Hroom; word.
Qed.

(** *** Delete starting at the supplied leaf *)

(* Given a leaf and owns_valid_snapshot_map G M, a true result yields M with the key
   removed. A false result preserves M. The contract makes no claim about
   whether the key exists elsewhere when the call returns false. *)
Lemma wp_FASTDelete
    (node_addr : loc) (G : node_addr_to_snapshot_map) (M : key_to_value_ptr_map) (key : w64) :
  {{{ is_pkg_init pkg_id.fast ∗ owns_valid_snapshot_map G M ∗
      ⌜node_addr_is_leaf G node_addr⌝ }}}
    @! fast.FASTDelete #node_addr #key
  {{{ (deleted : bool), RET #deleted;
      ∃ G', owns_valid_snapshot_map G' (if deleted then delete_spec M key else M) }}}.
Proof.
  (* Prove that lazy repair preserves M, then show that the shift
     removes exactly the requested binding on a hit. *)
  wp_start as "[Hstate %Hleaf]".
  destruct Hleaf as (s & Hs & Hleaf).
  iDestruct (open_leaf_for_write _ _ _ _ Hs Hleaf with "Hstate") as
    "(Hs & %Hread & %Hperm & %Hrange & %Hinj & Hclose)".
  iNamed "Hs". iDestruct "HMutex" as "#Hlock". try wp_auto. iPersist "node key".
  wp_apply (wp_Mutex__Lock with "[$Hlock]") as "[Hlocked _]". try wp_auto.
  wp_apply (wp_FASTRecover_leaf node_addr s Hleaf Hread with "[$HLeftmost $HSibling $HRecords $HCnt $HCapacity $HFlag $Hphys_records $Hlock]").
  { done. }
  iIntros (t) "[Ht %Hrepair]".
  destruct Hrepair as (Hrt & Hlt & Hsib & _ & Hdecode & Hcompact).
  iNamed "Ht". try wp_auto.
  destruct Hrt as ((Hnn & Hcnt & Hsort) & Hroom & Hcap).
  wp_bind (do_for _ _ _).
  iApply (wp_wand _ _ _ (fun v => ⌜v = execute_val⌝ ∗
      node_addr.[fast.Node.t,"Records"] ↦ (ns_fields t).(fast.Node.Records') ∗
      node_addr.[fast.Node.t,"Cnt"] ↦ (ns_fields t).(fast.Node.Cnt') ∗
      (ns_fields t).(fast.Node.Records') ↦* (ns_entries t ++ fast.Record.mk (ns_sentinel_key t) null :: ns_unused t) ∗
      ∃ phys_record_idx : w64, index_ptr ↦ phys_record_idx ∗
        ⌜phys_record_idx = W64 (-1) \/ exists pre phys_record post, ns_entries t = pre ++ phys_record :: post /\
             sint.Z phys_record_idx = Z.of_nat (length pre) /\ phys_record.(fast.Record.Key') = key⌝)%I
         with "[HRecords HCnt Hphys_records index i]").
  { iAssert (∃ i : w64, "i" ∷ i_ptr ↦ i ∗ "%Hi" ∷
        ⌜0 ≤ sint.Z i ≤ Z.of_nat (length (ns_entries t))⌝)%I with "[i]" as "Hfind".
    { iExists _. iFrame. iPureIntro. word. }
    wp_for "Hfind". wp_if_destruct.
    - assert (Hb : 0 ≤ sint.Z i < sint.Z (ns_fields t).(fast.Node.Records').(slice.len)) by word.
      assert (Hlt' : (Z.to_nat (sint.Z i) < length (ns_entries t))%nat) by lia.
      destruct (lookup_lt_is_Some_2 _ _ Hlt') as [phys_record Hr].
      have Hphys_record_lookup := lookup_app_l_Some _ (fast.Record.mk (ns_sentinel_key t) null :: ns_unused t) _ _ Hr.
      scan_read wp_record_Key phys_record Hb Hphys_record_lookup.
      destruct (decide (phys_record.(fast.Record.Key') = key)) as [Hkey|Hkey].
      + rewrite bool_decide_true; last done. try wp_auto. wp_for_post. iFrame.
        iSplit; first done. iPureIntro. right.
        apply list_elem_of_split_length in Hr as (pre & post & E & Ei).
        exists pre,phys_record,post. split_and!; try done; lia.
      + rewrite bool_decide_false; last done. try wp_auto. wp_for_post. iFrame. iPureIntro. word.
    - iFrame. iPureIntro. split; first done. left. word. }
  iIntros (?) "(-> & HRecords & HCnt & Hphys_records & %phys_record_idx & index & %Hindex)". try wp_auto.
  destruct Hindex as [->|(pre & phys_record & post & E & Hi & Hkey)].
  - try wp_auto. wp_apply (wp_Mutex__Unlock with "[$Hlock $Hlocked]"); first done.
    try wp_auto. iApply "HΦ". iExists (<[node_addr:=t]>G). iApply ("Hclose" with "[-]").
    { iFrame. done. }
    iPureIntro. split_and!; try done.
    by rewrite Hdecode.
  - assert (Hidx : phys_record_idx ≠ W64 (-1)) by word.
    rewrite bool_decide_false; last word. try wp_auto.
    have Htotal := f_equal (@length _) E. rewrite length_app /= in Htotal.
    assert (Hbound : 0 ≤ sint.Z phys_record_idx < sint.Z (ns_fields t).(fast.Node.Records').(slice.len)) by word.
    assert (Hlt' : (Z.to_nat (sint.Z phys_record_idx) < length (ns_entries t))%nat) by lia.
    iRename "index" into "i". iRename "leftPtr" into "left".
    scan_left node_addr t phys_record_idx index_ptr leftPtr_ptr Hbound. iRename "i" into "index".
    wp_if_join (fun v => ⌜v = execute_val⌝ ∗ ∃ flag : w64,
                   node_addr.[fast.Node.t,"SearchDirFlag"] ↦ flag)%I with "[HFlag]".
    { iFrame. done. } { iFrame. done. }
    iIntros (?) "(-> & %flag & HFlag)". try wp_auto.
    iEval (rewrite E -app_assoc /=) in "Hphys_records".
    have Hphys_record_lookup : (pre ++ phys_record :: post ++ fast.Record.mk (ns_sentinel_key t) null :: ns_unused t)
           !! Z.to_nat (sint.Z phys_record_idx) = Some phys_record by (apply lookup_phys_record_after; lia).
    write_at wp_record_set_Ptr phys_record Hbound Hphys_record_lookup.
    wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
    rewrite -Hcompact E in Hperm.
    assert (Hnewperm : map record_pair (pre ++ post) ++ valid_leaf_pairs (delete node_addr G) ≡ₚ map_to_list (delete_spec M key)).
    { rewrite -Hkey. by apply (delete_leaf_permutation _ _ phys_record). }
    destruct (deleted_spec_values M key Hrange Hinj) as [Hrange' Hinj'].
    destruct (compact_leaf_pairs _ _ _ Hnewperm Hrange' Hinj') as [Hnn' Hdecode'].
    assert (Hsrt : StronglySorted (fun a b : Z * loc => a.1 < b.1) (map record_pair (pre ++ post))).
    { unfold snapshot_is_leaf in Hlt. rewrite Hlt Hdecode -Hcompact E map_app /= in Hsort.
      rewrite map_app. eapply sorted_remove_pair; exact Hsort. }
    (* Each step fills the hole with the next record. When the next record is
       the sentinel, the hole becomes the new sentinel. *)
    clear i_ptr. wp_auto.
    iAssert (∃ (copied todo : list fast.Record.t) (hole : fast.Record.t) (j : w64),
          "i" ∷ i_ptr ↦ j ∗ "Hphys_records" ∷ (ns_fields t).(fast.Node.Records') ↦*
            (copied ++ hole :: todo ++ fast.Record.mk (ns_sentinel_key t) null :: ns_unused t) ∗
          "%Hcopied" ∷ ⌜copied ++ todo = pre ++ post⌝ ∗
          "%Hj" ∷ ⌜sint.Z j = Z.of_nat (length copied)⌝)%I with "[i Hphys_records]" as "Hshift".
    { iExists pre,post,_,phys_record_idx. iFrame. done. }
    wp_for "Hshift".
    have Hlens := f_equal (@length _) Hcopied. rewrite !length_app in Hlens.
    assert (Hjb : 0 ≤ sint.Z j < sint.Z (ns_fields t).(fast.Node.Records').(slice.len)) by lia.
    assert (Hnextb : 0 ≤ sint.Z (word.add j (W64 1)) < sint.Z (ns_fields t).(fast.Node.Records').(slice.len)) by word.
    assert (Hhole : (copied ++ hole :: todo ++ fast.Record.mk (ns_sentinel_key t) null :: ns_unused t)
            !! Z.to_nat (sint.Z j) = Some hole) by (apply lookup_phys_record_after; lia).
    destruct todo as [|next todo].
    + have Hsent : (copied ++ hole :: fast.Record.mk (ns_sentinel_key t) null :: ns_unused t)
          !! Z.to_nat (sint.Z (word.add j (W64 1))) = Some (fast.Record.mk (ns_sentinel_key t) null).
      { rewrite lookup_app_r; last word. replace (_ - _)%nat with 1%nat by word. done. }
      scan_read wp_record_Ptr (fast.Record.mk (ns_sentinel_key t) null) Hnextb Hsent.
      simpl. try wp_auto.
      write_at wp_record_set_Ptr hole Hjb Hhole.
      wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
      rewrite decide_True; last exact Hjb. wp_pures.
      wp_apply wp_fast_flush. try iIntros "_". try wp_auto.
      wp_apply (wp_Mutex__Unlock with "[$Hlock $Hlocked]"); first done.
      try wp_auto. wp_for_post. try wp_auto.
      rewrite app_nil_r in Hcopied. subst copied.
      set (new := updated_snapshot t (pre ++ post) (fast.Record.mk (ns_sentinel_key t) null :: ns_unused t)
         hole.(fast.Record.Key') (word.sub (ns_fields t).(fast.Node.Cnt') (W64 1)) flag).
      iApply "HΦ". iExists (<[node_addr:=new]>G). iApply ("Hclose" with "[-]").
      { unfold node_ownership, new, updated_snapshot. simpl. iFrame. done. }
      iPureIntro. unfold new, updated_snapshot, snapshot_is_leaf, node_readable in *; simpl in *.
      rewrite Hlt Hdecode'. split_and!; try done; try congruence; try by rewrite map_app in Hsrt |- *.
      all: rewrite ?length_app /=; word.
    + assert (Hnext : forall h, (copied ++ h :: next :: todo ++ fast.Record.mk (ns_sentinel_key t) null :: ns_unused t)
               !! Z.to_nat (sint.Z (word.add j (W64 1))) = Some next).
      { intros h. rewrite lookup_app_r; last word. replace (_ - _)%nat with 1%nat by word. done. }
      assert (Hnonnull : next.(fast.Record.Ptr') ≠ null).
      { apply (proj1 (stdpp.list_relations.list.Forall_forall _ _) Hnn').
        rewrite <-Hcopied. apply elem_of_app. right. by left. }
      scan_read wp_record_Ptr next Hnextb (Hnext hole).
      rewrite bool_decide_false; last done. try wp_auto.
      scan_read wp_record_Key next Hnextb (Hnext hole).
      write_at wp_record_set_Key hole Hjb Hhole.
      wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
      scan_read wp_record_Ptr next Hnextb (Hnext (fast.Record.mk next.(fast.Record.Key') hole.(fast.Record.Ptr'))).
      let mid := constr:(fast.Record.mk next.(fast.Record.Key') hole.(fast.Record.Ptr')) in
      assert (Hmid : (copied ++ mid :: next :: todo ++ fast.Record.mk (ns_sentinel_key t) null :: ns_unused t)
          !! Z.to_nat (sint.Z j) = Some mid) by (apply lookup_phys_record_after; lia);
      write_at wp_record_set_Ptr mid Hjb Hmid.
      wp_apply wp_fast_fence. try iIntros "_". try wp_auto.
      wp_apply wp_fast_boundary. try iIntros (b) "_". try wp_auto.
      wp_if_join (fun v => ⌜v = execute_val⌝ ∗ i_ptr ↦ j ∗
              node_addr.[fast.Node.t,"Records"] ↦ (ns_fields t).(fast.Node.Records'))%I with "[i HRecords]".
      { rewrite decide_True; last exact Hjb. wp_pures.
        wp_apply wp_fast_flush. try iIntros "_". try wp_auto. iFrame. done. }
      { iFrame. done. }
      iIntros (?) "(-> & i & HRecords)". try wp_auto. wp_for_post.
      iFrame "HRecords HLeftmost HCnt HCapacity HMutex HSibling HFlag HΦ Hlocked Hclose".
      iExists (copied ++ [next]),todo,next,_. rewrite -!app_assoc /=.
      destruct next. simpl. iFrame. iPureIntro. split; first done. rewrite length_app /=. word.
Qed.

(** *** Search the supplied leaf and return a possible sibling redirect *)

(* The call returns owns_valid_snapshot_map G M and the two pointers specified
   by one_node_search_result_is_correct. The caller can continue the search
   with another call if the returned sibling pointer is non-null. *)
Lemma wp_LockFreeSearch
    (node_addr : loc) (G : node_addr_to_snapshot_map) (M : key_to_value_ptr_map) (key : w64) :
  {{{ is_pkg_init pkg_id.fast ∗ owns_valid_snapshot_map G M ∗
      ⌜node_addr_is_leaf G node_addr⌝ }}}
    @! fast.LockFreeSearch #node_addr #key
  {{{ (ptr sibling_node_addr : loc), RET (#ptr, #sibling_node_addr);
      owns_valid_snapshot_map G M ∗
      ⌜one_node_search_result_is_correct G node_addr key ptr sibling_node_addr⌝ }}}.
Proof.
  (* Prove that either scan direction returns the interpreted lookup
     result for this leaf or the sibling selected by the code. *)
  wp_start as "[Hstate %Hleaf]".
  destruct Hleaf as (s & Hnode & Hleaf).
  iDestruct "Hstate" as "[%Hwf Hnodes]".
  destruct Hwf as (Hglobal & Hread).
  pose proof (Hread _ _ Hnode) as Hreadable.
  destruct (Hread _ _ Hnode) as ((Hnonnull & Hcnt & Hsorted) & Hroom & Hcapacity).
  iDestruct (big_sepM_lookup_acc with "Hnodes") as "[Hs Hclose]"; first exact Hnode.
  iNamed "Hs". try wp_auto. iPersist "key node".
  wp_for.
  iAssert (scan_fields node_addr s) with "[HRecords HLeftmost HCnt Hphys_records]" as "Hmem".
  { iFrame. }
  wp_if_join (fun v => ⌜v = execute_val⌝ ∗ scan_fields node_addr s ∗
    ∃ p : loc, ret_ptr ↦ p ∗
      ⌜match decoded_node_map s !! uint.Z key with
        | None => p = null | Some q => p = q /\ p ≠ null end⌝)%I with "[Hmem ret]".
  - iNamed "Hmem". try wp_auto.
    iAssert (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗
        "%Hi" ∷ ⌜0 ≤ sint.Z i ≤ Z.of_nat (length (ns_entries s))⌝ ∗
        "%Hbefore" ∷ ⌜forall j p, phys_record_hit s key j p -> sint.Z i ≤ Z.of_nat j⌝)%I
        with "[i]" as "Hscan".
    { iExists _. iFrame. iPureIntro. split; [word|intros; word]. }
    wp_for "Hscan".
    assert (Hbound : 0 ≤ sint.Z i < sint.Z (ns_fields s).(fast.Node.Records').(slice.len)) by lia.
    destruct (decide (sint.Z i = Z.of_nat (length (ns_entries s)))) as [Hend|Hmore].
    + assert (Hphys_record_lookup : (ns_entries s ++ fast.Record.mk (ns_sentinel_key s) null :: ns_unused s)
          !! Z.to_nat (sint.Z i) = Some (fast.Record.mk (ns_sentinel_key s) null)).
      { rewrite Hend Nat2Z.id lookup_app_r // Nat.sub_diag. done. }
      scan_read wp_record_Ptr (fast.Record.mk (ns_sentinel_key s) null) Hbound Hphys_record_lookup.
      simpl. try wp_pures. cleanup_bool_decide. try wp_auto.
      assert (Hmiss : decoded_node_map s !! uint.Z key = None).
      { apply lookup_no_hit; first done. intros j p Hhit.
        pose proof (phys_record_hit_in_bounds _ _ _ _ Hhit). specialize (Hbefore j p Hhit). lia. }
      iSplit; first done. iSplitL "HRecords HCnt HLeftmost Hphys_records"; first iFrame.
      iExists null. iFrame. by rewrite Hmiss.
    + assert (Hlt : (Z.to_nat (sint.Z i) < length (ns_entries s))%nat) by lia.
      destruct (lookup_lt_is_Some_2 _ _ Hlt) as [phys_record Hr].
      assert (Hphys_record_lookup : (ns_entries s ++ fast.Record.mk (ns_sentinel_key s) null :: ns_unused s)
          !! Z.to_nat (sint.Z i) = Some phys_record) by (rewrite lookup_app_l //).
      pose proof (Forall_lookup_1 _ _ _ _ Hnonnull Hr) as Hptr.
      scan_read wp_record_Ptr phys_record Hbound Hphys_record_lookup.
      rewrite bool_decide_false; last exact Hptr. wp_pures. cleanup_bool_decide. try wp_auto.
      scan_read wp_record_Key phys_record Hbound Hphys_record_lookup.
      destruct (decide (phys_record.(fast.Record.Key') = key)) as [Hkey|Hkey].
      * rewrite bool_decide_true; last done. try wp_auto.
        scan_left node_addr s i i_ptr left_ptr Hbound.
        scan_read wp_record_Ptr phys_record Hbound Hphys_record_lookup.
        destruct (decide (preceding_ptr (ns_fields s).(fast.Node.LeftmostPtr') (ns_entries s)
                 (Z.to_nat (sint.Z i)) = phys_record.(fast.Record.Ptr'))) as [Hdup|Hvalid].
        -- rewrite bool_decide_true; last done. try wp_auto. scan_skip s key i Hr Hbefore.
        -- rewrite bool_decide_false; last done. try wp_auto.
           scan_found s key i phys_record Hr Hbound Hphys_record_lookup Hreadable.
      * rewrite bool_decide_false; last done. try wp_auto. scan_skip s key i Hr Hbefore.
  - iNamed "Hmem". try wp_auto.
    iAssert (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗
        "%Hi" ∷ ⌜-1 ≤ sint.Z i < Z.of_nat (length (ns_entries s))⌝ ∗
        "%Hafter" ∷ ⌜forall j p, phys_record_hit s key j p -> Z.of_nat j ≤ sint.Z i⌝)%I
        with "[i]" as "Hscan".
    { iExists _. iFrame. iPureIntro. split; first word.
      intros j p Hhit. pose proof (phys_record_hit_in_bounds _ _ _ _ Hhit). word. }
    wp_for "Hscan". wp_if_destruct.
    + assert (Hbound : 0 ≤ sint.Z i < sint.Z (ns_fields s).(fast.Node.Records').(slice.len)) by word.
      assert (Hlt : (Z.to_nat (sint.Z i) < length (ns_entries s))%nat) by lia.
      destruct (lookup_lt_is_Some_2 _ _ Hlt) as [phys_record Hr].
      assert (Hphys_record_lookup : (ns_entries s ++ fast.Record.mk (ns_sentinel_key s) null :: ns_unused s)
          !! Z.to_nat (sint.Z i) = Some phys_record) by (rewrite lookup_app_l //).
      pose proof (Forall_lookup_1 _ _ _ _ Hnonnull Hr) as Hptr.
      scan_read wp_record_Key phys_record Hbound Hphys_record_lookup.
      destruct (decide (phys_record.(fast.Record.Key') = key)) as [Hkey|Hkey].
      * rewrite bool_decide_true; last done. try wp_auto.
        scan_read wp_record_Ptr phys_record Hbound Hphys_record_lookup.
        scan_left node_addr s i i_ptr left_ptr Hbound.
        rewrite bool_decide_false; last exact Hptr. try wp_auto.
        destruct (decide (preceding_ptr (ns_fields s).(fast.Node.LeftmostPtr') (ns_entries s)
                 (Z.to_nat (sint.Z i)) = phys_record.(fast.Record.Ptr'))) as [Hdup|Hvalid].
        -- rewrite bool_decide_true; last done. try wp_auto. scan_skip s key i Hr Hafter.
        -- rewrite bool_decide_false; last done. try wp_auto.
           scan_found s key i phys_record Hr Hbound Hphys_record_lookup Hreadable.
      * rewrite bool_decide_false; last done. try wp_auto. scan_skip s key i Hr Hafter.
    + assert (Hmiss : decoded_node_map s !! uint.Z key = None).
      { apply lookup_no_hit; first done. intros j p Hhit. specialize (Hafter j p Hhit). word. }
      iSplit; first done. iSplitL "HRecords HCnt HLeftmost Hphys_records"; first iFrame.
      iExists null. iFrame. by rewrite Hmiss.
  - iIntros (?) "(-> & Hmem & %p & ret & %Hresult)". iNamed "Hmem".
    try wp_auto. wp_if_destruct; last contradiction.
    wp_for_post. try wp_auto.
    unfold one_node_search_result_is_correct, lookup_key_in_one_nodes_decoded_map.
    rewrite Hnode. destruct (decoded_node_map s !! uint.Z key) as [q|] eqn:Hlookup.
    + destruct Hresult as [-> Hq]. rewrite bool_decide_false; last done. try wp_auto.
      iApply "HΦ". iSplitL; last done. iSplit; first done. iApply "Hclose". iFrame. done.
    + subst p. try wp_auto.
      iAssert (snapshot_map_ownership G) with "[Hclose HRecords HLeftmost HCnt Hphys_records HSibling HCapacity HFlag HMutex]" as "HG".
      { iApply "Hclose". iFrame. done. }
      unfold search_redirect_to_sibling. rewrite Hnode.
      destruct (decide ((ns_fields s).(fast.Node.SiblingPtr') = null)) as [Hnil|Hright].
      * rewrite Hnil. try wp_auto.
        assert (G !! null = None) as Habsent.
        { apply eq_None_not_Some. intros [t Ht]. by destruct ((proj1 Hglobal) _ _ Ht). }
        rewrite Habsent. iApply "HΦ". iFrame. done.
      * rewrite bool_decide_false; last exact Hright. try wp_auto.
        destruct ((proj1 Hglobal) _ _ Hnode) as [_ [Hbad|[t Ht]]]; first contradiction.
        rewrite Ht.
        wp_bind (![go.uint64] (StructFieldRef fast.Record _ _))%E.
        iApply (wp_first_phys_record_key _ _ _ Ht (Hread _ _ Ht) with "HG").
        iNext. iIntros "HG". try wp_auto.
        destruct (decide (uint.Z (first_phys_record_key t) ≤ uint.Z key)) as [Hle|Hgt].
        -- rewrite bool_decide_true; last word. try wp_auto. iApply "HΦ". iFrame. done.
        -- rewrite bool_decide_false; last word. try wp_auto. iApply "HΦ". iFrame. done.
Qed.

End fast_proof.
