(** For every search that returns under the interference model, there must be an
    instant during the call when the node contained the exact key-pointer pair
    returned on a hit or the queried key was absent on a miss. *)

(* ====================================================================== *)
(** * Part I — The search contract and the state shared by readers and writers *)
(* ====================================================================== *)

(** ** 1. The result a search must justify while a writer updates the node *)

(** fast18-hwang.pdf: Section 5 describes two cases. A search scans forward while inserts shift records right and backward while
    deletes shift records left. Algorithm 3 retries when the direction counter changes during a scan. Both cases must justify the
    same single-node search result. *)

(** directional.rs and spec.rs: [search] finds an instant in its sampled history where [result_at] holds. A hit names the exact
    key and value. A miss requires absence throughout the node at the chosen instant. *)

(** MailAPI.v and MailTriples.v: [Pickup_Start] chooses the mailbox contents at one instant and [pickup_refinement] justifies that
    choice. Here the search proof must find a suitable instant in the node history, since an overlapping writer can remove or move a pair. *)

(** FastSpec.v: [node_at] gives the logical contents of the target node at each instant in the search and writer history.
    Later sections will specify how permitted inserts and deletes change that history and what the reader observes along it.
    Both scan directions use the witness below for the same history that the reader scanned. *)

From Perennial.goose_lang Require Import locations.                                                                            (* Use the location type for the node address and returned pointer. *)
From Perennial.Helpers Require Import Integers.                                                                                (* Use 64-bit keys, as in the shared search specification. *)
Require Import FastSpec.                                                                                                       (* Use the shared abstract node state and search step. *)

Definition search_result_has_witness                                                                                           (* State when one returning search has a correct answer. *)
    (node_at : nat -> FastSpec.State) (invoke_time return_time : nat)                                                          (* Take the logical node history and the call's endpoints in that history. *)
    (node_addr : loc) (key : w64) (ptr sibling_node_addr : loc) : Prop :=                                                      (* Use the target address, query, and two returned pointers. *)
  exists time,                                                                                                                 (* Pick one instant to justify the full answer. *)
    (invoke_time <= time <= return_time)%nat /\                                                                                (* The instant lies within the call, including its endpoints. *)
    FastSpec.step (FastSpec.LockFreeSearch node_addr key)                                                                      (* Use the same search operation for either kind of overlapping writer. *)
      (node_at time) (ptr, sibling_node_addr) (node_at time).                                                                  (* Search returns this answer and leaves the chosen state unchanged. *)

Lemma search_hit_witness_iff node_at invoke_time return_time node_addr key ptr :                                               (* Describe what a hit must show for either scan direction. *)
  ptr <> null ->                                                                                                               (* A hit returns a non-nil data pointer. *)
  (search_result_has_witness node_at invoke_time return_time node_addr key ptr null <->                                        (* The single-node result has a nil sibling. *)
   exists time,                                                                                                                (* Use one instant for both the key and its pointer. *)
     (invoke_time <= time <= return_time)%nat /\                                                                               (* Keep that instant within the search call. *)
     FastSpec.state_wf (node_at time) /\ node_addr = FastSpec.node_addr (node_at time) /\                                      (* The state describes the requested node and is well-formed. *)
     In (key, ptr) (FastSpec.node_valid_pairs (node_at time))).                                                                (* The exact pair occurs in the node's logical contents at that instant. *)
Proof.                                                                                                                         (* Apply the shared hit rule to the chosen state. *)
  intros Hptr. split.                                                                                                          (* Keep the non-nil pointer fact and prove both directions. *)
  - intros (time & Htime & Hstep).                                                                                             (* Take the witness instant and the search step it justifies. *)
    apply (FastSpec.search_step_hit_iff _ _ _ _ _ Hptr) in Hstep.                                                              (* Read the exact pair out of the abstract search step. *)
    exists time. tauto.                                                                                                        (* Keep the original instant and its bounds. *)
  - intros (time & Htime & Hwf & Haddr & Hpair).                                                                               (* Start with the exact pair in a well-formed state of the requested node. *)
    exists time. split; first exact Htime.                                                                                     (* Use that same instant and retain its call bounds. *)
    apply (FastSpec.search_step_hit_iff _ _ _ _ _ Hptr). auto.                                                                 (* The pair at this instant justifies the hit. *)
Qed.                                                                                                                           (* A hit has a witness exactly when its pair occurs during the call. *)

Lemma search_miss_witness_iff node_at invoke_time return_time node_addr key :                                                  (* Describe what a miss must show for either scan direction. *)
  search_result_has_witness node_at invoke_time return_time node_addr key null null <->                                        (* A miss on the single node returns two nil pointers. *)
  exists time,                                                                                                                 (* Choose one instant for the absence test. *)
    (invoke_time <= time <= return_time)%nat /\                                                                                (* Keep that instant within the search call. *)
    FastSpec.state_wf (node_at time) /\ node_addr = FastSpec.node_addr (node_at time) /\                                       (* The state describes the requested node and is well-formed. *)
    (forall ptr, ~ In (key, ptr) (FastSpec.node_valid_pairs (node_at time))).                                                  (* At that instant no valid pair anywhere in the node has this key. *)
Proof.                                                                                                                         (* Apply the shared miss rule to the chosen state. *)
  split.                                                                                                                       (* Read a miss as absence and then derive a miss from absence. *)
  - intros (time & Htime & Hstep).                                                                                             (* Take the witness instant where the abstract search missed. *)
    apply FastSpec.search_step_miss_iff in Hstep.                                                                              (* Extract absence from every valid pair at that instant. *)
    exists time. tauto.                                                                                                        (* Use that instant as the witness of absence. *)
  - intros (time & Htime & Hwf & Haddr & Habsent).                                                                             (* Start with absence throughout the node at this instant. *)
    exists time. split; first exact Htime.                                                                                     (* Keep the instant within the call. *)
    apply FastSpec.search_step_miss_iff. auto.                                                                                 (* Absence at this instant justifies the two nil return values. *)
Qed.                                                                                                                           (* A miss has one witness for the whole node. *)

Lemma search_witness_extend_interval node_at invoke_time return_time scan_start scan_end node_addr key ptr sibling_node_addr : (* An accepted scan can supply the witness for its enclosing call. *)
  (invoke_time <= scan_start)%nat ->                                                                                           (* The accepted scan starts during the call. *)
  (scan_end <= return_time)%nat ->                                                                                             (* The accepted scan ends by the time the call returns. *)
  search_result_has_witness node_at scan_start scan_end node_addr key ptr sibling_node_addr ->                                 (* The accepted scan has a witness on this node history. *)
  search_result_has_witness node_at invoke_time return_time node_addr key ptr sibling_node_addr.                               (* Use that witness for the same result over the full interval. *)
Proof.                                                                                                                         (* Keep the witness instant and extend the time bounds. *)
  intros Hstart Hend (time & Htime & Hstep).                                                                                   (* Take the call bounds and the witnessed step within the scan. *)
  exists time. split; last exact Hstep.                                                                                        (* Keep the search step at the original instant. *)
  lia.                                                                                                                         (* The call interval contains the scan interval. *)
Qed.                                                                                                                           (* Earlier retries leave the accepted scan's witness within the call. *)

(** ** 2. What a reader can observe at one instant *)

(** fast18-hwang.pdf: Section 3.2 explains why equal neighboring pointers invalidate a key. Algorithm 3 uses the nil sentinel,
    the direction counter, and the count to guide a scan. The shared node image supplies these values and the physical slots. *)

(** directional.rs, spec.rs, search_over_insert_no_aba_generic.rs, and search_over_delete.rs: A reader samples individual values,
    and the writer can advance between samples. The definitions below describe one sample. Later sections give the rules for
    successive images, including any restrictions on the keys and pointers in unused slots. *)

(** MailAPILemmas.v and MailHeap.v: [deref_step_inv_do] identifies the value at an offset, and [HeapInv_agree_slice] ties slice
    contents to the current state. The reads below also get their value from the image at the instant of that read. *)

(** MailTriples.v and perennial_sosp2019.pdf: [ExecInv] relates the shared state to its representation. Sections 4 and 6.1 of
    the paper explain how access to shared state is justified. Here the model supplies one image for each read. The proof
    connecting a concrete access to such an image can use this same relation later. *)

From Demo Require Import fast_bugfree.                                                                              (* Use the header and record field names carried by the shared node image. *)

Definition read_search_direction (image : FastSpec.node_image) : w64 :=                                     (* Read the full direction counter from this image. *)
  image.(FastSpec.image_node).(fast.Node.SearchDirFlag').                                                   (* The reader can use parity to choose a direction and the full value to check it. *)

Definition read_count (image : FastSpec.node_image) : Z :=                                                  (* Read the count as a signed integer. *)
  sint.Z image.(FastSpec.image_node).(fast.Node.Cnt').                                                      (* Keep the value stored in the image, which may differ from the number of valid pairs. *)

Definition read_slot_key (image : FastSpec.node_image) (index : nat) : option w64 :=                        (* Read a key at a physical slot index. *)
  option_map fast.Record.Key' (nth_error image.(FastSpec.image_records) index).                             (* Return None when the index is outside the record array. *)

Definition read_right_ptr (image : FastSpec.node_image) (index : nat) : option loc :=                       (* Read the right pointer stored in the given slot. *)
  option_map fast.Record.Ptr' (nth_error image.(FastSpec.image_records) index).                             (* Some null means the slot exists and its pointer is nil. *)

Definition read_left_ptr (image : FastSpec.node_image) (index : nat) : option loc :=                        (* Read the pointer immediately to the left of a slot. *)
  match index with                                                                                          (* The first slot takes its left pointer from the header. *)
  | O => Some image.(FastSpec.image_node).(fast.Node.LeftmostPtr')                                          (* This header pointer may itself be nil. *)
  | S previous => read_right_ptr image previous                                                             (* Each later slot uses the preceding record's right pointer. *)
  end.                                                                                                      (* Each call describes a single observation from the supplied image. *)

(** FastSpec.v: The relation below connects one image to the logical node used in Section 1. It expresses fixed shape and
    agreement with [valid_pairs]. The writer proof must establish when this relation holds as a shift progresses. *)

Definition node_image_represents (image : FastSpec.node_image) (state : FastSpec.State) : Prop :=           (* Relate one image to the abstract node state. *)
  FastSpec.state_wf state /\                                                                                (* Require the abstract contents and capacity to satisfy the shared state rules. *)
  image.(FastSpec.image_node).(fast.Node.SiblingPtr') = null /\                                             (* Consider a single node with no sibling. *)
  sint.Z image.(FastSpec.image_node).(fast.Node.NodeCapacity') = Z.of_nat state.(FastSpec.node_capacity) /\ (* The header and abstract state agree on capacity. *)
  length image.(FastSpec.image_records) = S state.(FastSpec.node_capacity) /\                               (* The array includes one extra slot for the sentinel. *)
  FastSpec.valid_pairs image.(FastSpec.image_node).(fast.Node.LeftmostPtr') image.(FastSpec.image_records)  (* Decode the slots from the header's leftmost pointer. *)
    = state.(FastSpec.node_valid_pairs).                                                                    (* The decoded pairs are exactly the logical contents. *)

(** MailAPI.v and MailRefinement.v: [initP] describes the abstract start, and [init_exec_inner] establishes the representation
    from the initial resources. For the abstract FAST model, [clean_node_image] supplies the starting image facts whether the
    node is empty or populated. A newly initialized node also satisfies [FastSpec.initP]. *)

Lemma clean_node_image_observations image state :                                                           (* Extract the representation, count, and sentinel facts from a clean image. *)
  FastSpec.clean_node_image state image.(FastSpec.image_node) image.(FastSpec.image_records) ->             (* Start with the shared clean-image condition. *)
  node_image_represents image state /\                                                                      (* The image represents the current logical node. *)
  read_count image = Z.of_nat (length state.(FastSpec.node_valid_pairs)) /\                                 (* Its signed count equals the number of valid pairs. *)
  read_right_ptr image (length state.(FastSpec.node_valid_pairs)) = Some null.                              (* The sentinel is in the slot immediately after those pairs. *)
Proof.                                                                                                      (* Read these facts from the shared image predicates. *)
  intros (Hrecoverable & Hcount & sentinel & Hslot & Hnil).                                                 (* Get the count and sentinel facts from the clean image. *)
  destruct Hrecoverable as (Hwf & Hsibling & Hcapacity & Hlength & Hdecode & _).                            (* Get the shape and decoded contents from the underlying image. *)
  split.                                                                                                    (* Prove the representation first, then the observations. *)
  - exact (conj Hwf (conj Hsibling (conj Hcapacity (conj Hlength Hdecode)))).                               (* Reuse the shape and decoder equalities from the image. *)
  - split; first exact Hcount.                                                                              (* The modeled count reads the header word from the clean image. *)
    unfold read_right_ptr. rewrite Hslot. simpl. now rewrite Hnil.                                          (* Reading that slot returns the sentinel's nil pointer. *)
Qed.                                                                                                        (* These facts also apply when a populated node is full. *)

Lemma initial_node_image_observations image state node_addr capacity :                                      (* Specialize the clean-image facts to a new empty node. *)
  FastSpec.initP node_addr capacity state ->                                                                (* The abstract starting state has no valid pairs. *)
  FastSpec.clean_node_image state image.(FastSpec.image_node) image.(FastSpec.image_records) ->             (* Supply a clean starting image for that state. *)
  node_image_represents image state /\ read_count image = 0%Z /\ read_right_ptr image O = Some null.        (* Both scans see an empty node through their starting checks. *)
Proof.                                                                                                      (* Use the same facts as for a populated clean node. *)
  intros (_ & _ & _ & Hempty) Hclean.                                                                       (* Initialization tells us that the list of valid pairs is empty. *)
  apply clean_node_image_observations in Hclean as (Hrepresents & Hcount & Hsentinel).                      (* Read the shape, count, and sentinel of this image. *)
  rewrite Hempty in Hcount, Hsentinel.                                                                      (* Place the sentinel at slot zero and set the expected count to zero. *)
  exact (conj Hrepresents (conj Hcount Hsentinel)).                                                         (* Combine the representation with the two empty-node observations. *)
Qed.                                                                                                        (* The empty node supplies a zero count and a nil right pointer in slot zero. *)

(** ** 3. Who may read, who may write, and what a reader can remember *)

(** fast18-hwang.pdf: Sections 5 and 5.2 describe searches that proceed while a writer holds exclusive access to change the node.
    The abstract access rules below allow one active insert or delete at a time. Searches can overlap that writer and one another. *)

(** MailAPI.v and MailAPILemmas.v: The mailbox status controls when a thread may acquire, use, and release the lock.
    The FAST model records which writer has the right to modify this node and which operation it is performing. *)

Inductive writer_kind :=                                                                                            (* Identify the kinds of calls that can modify the node. *)
| InsertWriter                                                                                                      (* The active call is an insert. *)
| DeleteWriter.                                                                                                     (* The active call is a delete. *)

Inductive writer_action :=                                                                                          (* Name the steps that change or exercise the writer's access. *)
| WriterBegin (writer_id : nat) (kind : writer_kind)                                                                (* Claim an idle node for this writer call. *)
| WriterUpdate (writer_id : nat) (kind : writer_kind)                                                               (* Take a step that may modify the node. *)
| WriterEnd (writer_id : nat) (kind : writer_kind).                                                                 (* Give up access when this writer call is done. *)

Inductive writer_access_step : option (nat * writer_kind) -> writer_action -> option (nat * writer_kind) -> Prop := (* Relate the active writer before and after one action. *)
| writer_begin writer_id kind :                                                                                     (* A writer can begin when the node is idle. *)
    writer_access_step None (WriterBegin writer_id kind) (Some (writer_id, kind))                                   (* Record this writer and operation as active. *)
| writer_update writer_id kind :                                                                                    (* The active writer can take an update step. *)
    writer_access_step (Some (writer_id, kind)) (WriterUpdate writer_id kind) (Some (writer_id, kind))              (* Keep the same writer active across the update. *)
| writer_end writer_id kind :                                                                                       (* The active writer can end its call. *)
    writer_access_step (Some (writer_id, kind)) (WriterEnd writer_id kind) None.                                    (* Leave the node available to the next writer. *)

Lemma writer_update_has_owner active next writer_id kind :                                                          (* Identify who can change the node at an update step. *)
  writer_access_step active (WriterUpdate writer_id kind) next ->                                                   (* Start with an allowed update. *)
  active = Some (writer_id, kind) /\ next = active.                                                                 (* This writer must already be active and keeps its access. *)
Proof.                                                                                                              (* Inspect the rule that can allow an update. *)
  intros Hstep. inversion Hstep. auto.                                                                              (* Only the active-writer update rule matches this action. *)
Qed.                                                                                                                (* A writer keeps exclusive access while it makes successive changes. *)

(** [writer_access_step] governs access. Later sections give the image changes allowed at [WriterUpdate]. A search just uses
    the read functions from Section 2, so two searches can observe the same image without changing who may write. Once one
    writer ends, another can begin even if a search that overlapped the first writer is still running. *)

(** MailHeap.v, MailTriples.v, and MailRefinement.v: [HeapInv_agree_slice] ties a read to the current contents, and the operation
    proofs use the shared [ExecInv] across steps. During pickup, [MailboxStatusInterp] lets the proof keep its earlier message
    set because delivery only adds messages. FAST deletion can remove pairs. An observation here records the time it was made. *)

(** perennial_sosp2019.pdf, directional.rs, and spec.rs: The Perennial proof ties each shared-state fact to a step. The Verus
    model lets successive reads see different samples. Here each observation names an instant in the same history as its search. *)

Definition search_observed {A : Type}                                                                               (* Describe one value a search observed. *)
    (image_at : nat -> FastSpec.node_image) (invoke_time return_time time : nat)                                    (* Use the node's history and the search's interval from Section 1. *)
    (read_value : FastSpec.node_image -> A) (value : A) : Prop :=                                                   (* Supply the read from Section 2 and its observed result. *)
  (invoke_time <= time <= return_time)%nat /\                                                                       (* This observation was made during the search. *)
  read_value (image_at time) = value.                                                                               (* The result comes from the node image at this observation's own time. *)

Lemma search_observation_preserved {A : Type} image_at later_image_at                                               (* Keep an observation as the search continues. *)
    invoke_time return_time later_return_time time (read_value : FastSpec.node_image -> A) value :                  (* Use the same reading function and value. *)
  search_observed image_at invoke_time return_time time read_value value ->                                         (* Start from the earlier observation. *)
  image_at time = later_image_at time ->                                                                            (* The extended history has the same image at the observation time. *)
  (return_time <= later_return_time)%nat ->                                                                         (* The later interval ends at or after the earlier one. *)
  search_observed later_image_at invoke_time later_return_time time read_value value.                               (* The old observation remains valid at its recorded time. *)
Proof.                                                                                                              (* Keep the old image fact and update the time bound. *)
  intros ((Hstart & Hend) & Hvalue) Himage Hlater.                                                                  (* Read the earlier call bounds and the value from that instant. *)
  split.                                                                                                            (* Show the observation fits in the later interval and gives the same value. *)
  - split; first exact Hstart. lia.                                                                                 (* The invocation stays fixed and the end time can increase. *)
  - now rewrite <- Himage.                                                                                          (* Use the same image to recover the same value. *)
Qed.                                                                                                                (* Later changes leave intact what the search saw at this earlier instant. *)

(** *** Shared Iris ownership for the abstract node *)

(** MailTriples.v and Durability.v: [ExecInv] keeps the current abstract state with its representation.
    Durability's [node_lock_inv] transfers exclusive access on acquisition. Here the writer token
    gives authority to publish a change, and the shared invariant holds the current view even during
    a write so a search can take an observation. *)

(** New.ghost.mono_list: The invariant owns the append-only history. A reader keeps a persistent
    fact about an entry, indexed by its position in that history. Several reads can use the same entry.
    Sections 4 and 5 supply [allowed_update]. A later Goose proof must relate these abstract reads
    and updates to the real loads and stores and their heap permissions. *)

From iris.base_logic.lib Require Import invariants.                                                                               (* Use Iris invariants and their opening and closing rules. *)
From iris.proofmode Require Import proofmode.                                                                                     (* Use proof-mode tactics for shared and exclusive resources. *)
From New.ghost Require Import ghost_var mono_list.                                                                                (* Use Perennial's ghost variable and append-only history. *)

Section SharedNodeInvariant.                                                                                                      (* Define the shared resources for the abstract concurrency model. *)
  Context {Σ : gFunctors} `{!invGS Σ, !allG Σ}.                                                                                   (* Assume Iris invariant support and Perennial ghost ownership. *)

  Local Abbreviation node_view := (FastSpec.State * FastSpec.node_image)%type.                                                    (* Pair a logical state with the image a reader can sample. *)

  Inductive node_history_steps (allowed_update : writer_kind -> node_view -> node_view -> Prop) : list node_view -> Prop :=       (* Record which adjacent abstract views an update may produce. *)
  | node_history_start initial : node_history_steps allowed_update [initial]                                                      (* A history starts with its initial view. *)
  | node_history_append past current next kind :                                                                                  (* Extend an existing history by one update. *)
      node_history_steps allowed_update (past ++ [current]) ->                                                                    (* The earlier entries already follow the allowed update rules. *)
      allowed_update kind current next ->                                                                                         (* The writer's operation permits this change. *)
      node_history_steps allowed_update ((past ++ [current]) ++ [next]).                                                          (* Record the new view after the old last entry. *)

  Definition node_view_matches (addr : loc) (capacity : nat) (view : node_view) : Prop :=                                         (* Describe a view of the same isolated node. *)
    (fst view).(FastSpec.node_addr) = addr /\                                                                                     (* The logical state has the fixed node address. *)
    (fst view).(FastSpec.node_capacity) = capacity /\                                                                             (* Keep the capacity fixed across views. *)
    node_image_represents (snd view) (fst view).                                                                                  (* Relate the current image to its logical contents through Section 2. *)

  Definition node_writer_token (writer_name : gname) (writer_id : nat) (kind : writer_kind) : iProp Σ :=                          (* Give the active writer its share of the writer status. *)
    ghost_var writer_name (1/2) (Some (writer_id, kind)).                                                                         (* The share names the active writer and operation. *)

  Local Definition node_shared_inv_def (N : namespace) (writer_name history_name : gname)                                         (* Define the body of the shareable invariant. *)
      (addr : loc) (capacity : nat) (allowed_update : writer_kind -> node_view -> node_view -> Prop) : iProp Σ :=                 (* Fix the node and the relation for allowed writer changes. *)
    inv N (∃ (active : option (nat * writer_kind)) (past : list node_view) (current : node_view),                                 (* Choose the active writer, earlier history, and current view. *)
      ⌜node_view_matches addr capacity current /\ node_history_steps allowed_update (past ++ [current])⌝ ∗                        (* Keep the current view valid and the entire history legal. *)
      mono_list_auth_own history_name 1 (past ++ [current]) ∗                                                                     (* Own the entire history so published entries stay fixed. *)
      ghost_var writer_name (1/2) active ∗                                                                                        (* Keep one share of the writer status in the invariant. *)
      match active with                                                                                                           (* Store the other share when the node is idle. *)
      | None => ghost_var writer_name (1/2) active                                                                                (* An idle node keeps both shares inside the invariant. *)
      | Some _ => True                                                                                                            (* An active writer holds the other share. *)
      end)%I.                                                                                                                     (* Close the shared assertion. *)

  Local Definition node_shared_inv_aux : seal node_shared_inv_def.                                                                (* Seal the body so clients use the access lemmas. *)
  Proof. by eexists. Qed.                                                                                                         (* Package the invariant behind the sealed interface. *)
  Definition node_shared_inv := node_shared_inv_aux.(unseal).                                                                     (* Expose the shareable handle to proof clients. *)
  Local Lemma node_shared_inv_unseal : node_shared_inv = node_shared_inv_def.                                                     (* Open the representation inside this section's proofs. *)
  Proof. exact node_shared_inv_aux.(seal_eq). Qed.                                                                                (* Use the equality supplied by the seal. *)

  Global Instance node_shared_inv_persistent N writer_name history_name addr capacity allowed_update :                            (* Readers and writers can use the same invariant handle. *)
    Persistent (node_shared_inv N writer_name history_name addr capacity allowed_update).                                         (* Express that the handle can be shared. *)
  Proof. rewrite node_shared_inv_unseal. apply _. Qed.                                                                            (* An Iris invariant handle is persistent. *)

  Lemma init_node_shared_inv N E addr capacity allowed_update initial :                                                           (* Allocate the invariant for a valid initial view. *)
    node_view_matches addr capacity initial ->                                                                                    (* The initial image represents this logical node. *)
    ⊢ |={E}=> ∃ writer_name history_name, node_shared_inv N writer_name history_name addr capacity allowed_update.                (* Allocate names for the writer status and history. *)
  Proof.                                                                                                                          (* Prove this rule by tracking the shared resources. *)
    iIntros (Hinitial).                                                                                                           (* Start with the initial representation fact. *)
    iMod (ghost_var_alloc (None : option (nat * writer_kind))) as (writer_name) "[Hstatus Htoken]".                               (* Start idle and split the status into two halves. *)
    iMod (mono_list_own_alloc [initial]) as (history_name) "[Hhistory _]".                                                        (* Start the history with the initial view. *)
    iExists writer_name, history_name. rewrite node_shared_inv_unseal.                                                            (* Return the new names with their invariant. *)
    iApply inv_alloc. iNext. iExists None, [], initial. iFrame. iPureIntro. split; [exact Hinitial|constructor].                  (* Install the initial history and both idle shares. *)
  Qed.                                                                                                                            (* Close the proof. *)

  Lemma node_shared_try_begin N E writer_name history_name addr capacity allowed_update writer_id kind :                          (* Try to claim the node for an insert or delete. *)
    ↑N ⊆ E ->                                                                                                                     (* Allow the shared invariant to be opened at this step. *)
    node_shared_inv N writer_name history_name addr capacity allowed_update -∗                                                    (* Use the shared handle for this node. *)
    |={E}=> ∃ acquired : bool, if acquired then node_writer_token writer_name writer_id kind else True.                           (* Return a token precisely when this attempt acquires access. *)
  Proof.                                                                                                                          (* Prove this rule by tracking the shared resources. *)
    iIntros (Hmask) "Hinv". iEval (rewrite node_shared_inv_unseal) in "Hinv".                                                     (* Open the interface for this access proof. *)
    iInv "Hinv" as ">Hbody" "Hclose".                                                                                             (* Borrow the current resources and the obligation to restore them. *)
    iDestruct "Hbody" as (active past current) "(%Hview & Hhistory & Hstatus & Htoken)".                                          (* Get the current history and writer status. *)
    destruct active as [[owner owner_kind]|].                                                                                     (* Check whether the node already has a writer. *)
    - iMod ("Hclose" with "[Hhistory Hstatus]") as "_".                                                                           (* Restore the invariant for the busy node. *)
      { iNext. iExists (Some (owner, owner_kind)), past, current. iFrame. done. }                                                 (* Keep the existing writer active and the history intact. *)
      iModIntro. iExists false. done.                                                                                             (* Report that this attempt did not acquire the node. *)
    - iMod (ghost_var_update_halves (Some (writer_id, kind)) with "Hstatus Htoken") as "[Hstatus Htoken]".                        (* Set both status shares to the new writer's identity. *)
      iMod ("Hclose" with "[Hhistory Hstatus]") as "_".                                                                           (* Restore the shared resources after this access. *)
      { iNext. iExists (Some (writer_id, kind)), past, current. iFrame. done. }                                                   (* Publish the active writer and leave the history unchanged. *)
      iModIntro. iExists true. iExact "Htoken".                                                                                   (* Give the new writer its half of the status. *)
  Qed.                                                                                                                            (* Close the proof. *)

  Lemma node_shared_end N E writer_name history_name addr capacity allowed_update writer_id kind :                                (* Return the writer token when the call ends. *)
    ↑N ⊆ E ->                                                                                                                     (* Allow the shared invariant to be opened at this step. *)
    node_shared_inv N writer_name history_name addr capacity allowed_update -∗                                                    (* Use the shared handle for this node. *)
    node_writer_token writer_name writer_id kind ={E}=∗ True.                                                                     (* Require the writer's token to release the node. *)
  Proof.                                                                                                                          (* Prove this rule by tracking the shared resources. *)
    iIntros (Hmask) "Hinv Htoken". iEval (rewrite node_shared_inv_unseal) in "Hinv".                                              (* Take the shared handle and the writer's token. *)
    iInv "Hinv" as ">Hbody" "Hclose".                                                                                             (* Borrow the current resources and the obligation to restore them. *)
    iDestruct "Hbody" as (active past current) "(%Hview & Hhistory & Hstatus & _)".                                               (* Get the current history and writer status. *)
    iDestruct (ghost_var_agree with "Hstatus Htoken") as %->.                                                                     (* Identify the active writer by agreement with the shared status. *)
    iMod (ghost_var_update_halves None with "Hstatus Htoken") as "[Hstatus Htoken]".                                              (* Reset both shares to idle. *)
    iMod ("Hclose" with "[Hhistory Hstatus Htoken]") as "_".                                                                      (* Restore the shared resources after this access. *)
    { iNext. iExists None, past, current. iFrame. done. }                                                                         (* Return both idle shares and preserve the node history. *)
    done.                                                                                                                         (* Finish after restoring the required resources. *)
  Qed.                                                                                                                            (* Close the proof. *)

  Lemma node_writer_token_exclusive N E writer_name history_name addr capacity allowed_update                                     (* Prove that two writers cannot hold tokens for this node. *)
      first_id first_kind second_id second_kind :                                                                                 (* Allow the two claimed tokens to name arbitrary calls. *)
    ↑N ⊆ E ->                                                                                                                     (* Allow the shared invariant to be opened at this step. *)
    node_shared_inv N writer_name history_name addr capacity allowed_update -∗                                                    (* Use the shared handle for this node. *)
    node_writer_token writer_name first_id first_kind -∗                                                                          (* Assume the first claim to writer access. *)
    node_writer_token writer_name second_id second_kind ={E}=∗ False.                                                             (* Show that a second claim leads to a contradiction. *)
  Proof.                                                                                                                          (* Prove this rule by tracking the shared resources. *)
    iIntros (Hmask) "Hinv Hfirst Hsecond". iEval (rewrite node_shared_inv_unseal) in "Hinv".                                      (* Open the shared handle with the two claimed tokens. *)
    iInv "Hinv" as ">Hbody" "Hclose".                                                                                             (* Borrow the current resources and the obligation to restore them. *)
    iDestruct "Hbody" as (active past current) "(_ & _ & Hstatus & _)".                                                           (* Get the current history and writer status. *)
    iDestruct (ghost_var_agree with "Hfirst Hsecond") as %[= -> ->].                                                              (* The two shares would have to name the same writer. *)
    iAssert (ghost_var writer_name 1 (Some (second_id, second_kind))) with "[Hfirst Hsecond]" as "Hboth".                         (* Both claimed tokens together would own the full status. *)
    { iCombine "Hfirst Hsecond" as "Hboth". iExact "Hboth". }                                                                     (* Combine the two half shares. *)
    iDestruct (ghost_var_valid_2 with "Hboth Hstatus") as %[Hfraction _].                                                         (* The invariant's extra share would exceed the full status. *)
    exfalso. vm_compute in Hfraction. congruence.                                                                                 (* Compute the sum of the shares to rule out this case. *)
  Qed.                                                                                                                            (* Close the proof. *)

  Definition node_observed {A : Type} (history_name : gname) (time : nat)                                                         (* State that a reader observed a value at one history index. *)
      (read_value : FastSpec.node_image -> A) (value : A) : iProp Σ :=                                                            (* Name the Section 2 read and its result. *)
    (∃ view : node_view, ⌜read_value (snd view) = value⌝ ∗ mono_list_idx_own history_name time view)%I.                           (* Tie the read result to the recorded image at this index. *)

  Global Instance node_observed_persistent {A} history_name time (read_value : FastSpec.node_image -> A) value :                  (* A reader can keep or share its observation. *)
    Persistent (node_observed history_name time read_value value).                                                                (* Retaining an observation consumes no writer permission. *)
  Proof. unfold node_observed. apply _. Qed.                                                                                      (* The indexed history fact and the value equality are persistent. *)

  Lemma node_shared_read {A} N E writer_name history_name addr capacity allowed_update (read_value : FastSpec.node_image -> A) :  (* Take a read from the current shared view. *)
    ↑N ⊆ E ->                                                                                                                     (* Allow the shared invariant to be opened at this step. *)
    node_shared_inv N writer_name history_name addr capacity allowed_update -∗                                                    (* Use the shared handle for this node. *)
    |={E}=> ∃ past current,                                                                                                       (* Return the history prefix ending at the observed view. *)
      ⌜node_history_steps allowed_update (past ++ [current])⌝ ∗                                                                   (* The observed prefix follows the allowed writer rules. *)
      mono_list_lb_own history_name (past ++ [current]) ∗                                                                         (* Keep a persistent record of this prefix. *)
      node_observed history_name (length past) read_value (read_value (snd current)).                                             (* Record the value from the last view in that prefix. *)
  Proof.                                                                                                                          (* Prove this rule by tracking the shared resources. *)
    iIntros (Hmask) "Hinv". iEval (rewrite node_shared_inv_unseal) in "Hinv".                                                     (* Open the interface for this access proof. *)
    iInv "Hinv" as ">Hbody" "Hclose".                                                                                             (* Borrow the current resources and the obligation to restore them. *)
    iDestruct "Hbody" as (active past current) "(%Hview & Hhistory & Hstatus & Htoken)".                                          (* Get the current history and writer status. *)
    iPoseProof (mono_list_lb_own_get with "Hhistory") as "#Hpast".                                                                (* Get a persistent prefix from the owned history. *)
    iAssert (mono_list_idx_own history_name (length past) current) as "#Hcurrent".                                                (* Obtain the fact that the last view is at this index. *)
    { iApply (mono_list_idx_own_get with "Hpast"). rewrite lookup_app_r; last lia.                                                (* Compute the lookup at the boundary of the prefix. *)
      now rewrite Nat.sub_diag. }                                                                                                 (* The last view is the first entry after the earlier prefix. *)
    iMod ("Hclose" with "[Hhistory Hstatus Htoken]") as "_".                                                                      (* Restore the shared resources after this access. *)
    { iNext. iExists active, past, current. iFrame. done. }                                                                       (* Put the same view, history, and writer status back. *)
    iModIntro. iExists past, current.                                                                                             (* Return the prefix and the view just observed. *)
    iSplit; first by destruct Hview.                                                                                              (* Return the proof that the recorded history follows the rules. *)
    iSplit; first iExact "Hpast".                                                                                                 (* Give the reader its persistent copy of the prefix fact. *)
    unfold node_observed. iExists current. iSplit; first done. iExact "Hcurrent".                                                 (* Record this image and the value read from it. *)
  Qed.                                                                                                                            (* Close the proof. *)

  Lemma node_observed_in_history {A} history_name (history : list node_view) time (read_value : FastSpec.node_image -> A) value : (* Recover an earlier observation in a known history prefix. *)
    (time < length history)%nat ->                                                                                                (* The prefix extends at least as far as this observation. *)
    mono_list_lb_own history_name history -∗                                                                                      (* Use a persistent fragment of the same node history. *)
    node_observed history_name time read_value value -∗                                                                           (* Use the saved observation at its recorded index. *)
    ⌜∃ view, history !! time = Some view /\ read_value (snd view) = value⌝.                                                       (* Find the observed image and value in that prefix. *)
  Proof.                                                                                                                          (* Prove this rule by tracking the shared resources. *)
    iIntros (Htime) "Hhistory Hread".                                                                                             (* Take the prefix, its bound, and the saved read. *)
    iDestruct "Hread" as (view) "[%Hvalue Hview]".                                                                                (* Extract the view and value that the reader saw. *)
    iDestruct (mono_list_lb_idx_lookup with "Hhistory Hview") as %Hlookup; first exact Htime.                                     (* Use prefix agreement to recover the indexed view. *)
    iPureIntro. exists view. auto.                                                                                                (* Return the lookup and value as ordinary facts. *)
  Qed.                                                                                                                            (* Close the proof. *)

  Lemma node_shared_update N E writer_name history_name addr capacity allowed_update writer_id kind                               (* Publish an allowed update while keeping writer access. *)
      (update : node_view -> node_view) :                                                                                         (* Describe the next view from the current one. *)
    ↑N ⊆ E ->                                                                                                                     (* Allow the shared invariant to be opened at this step. *)
    (forall current, node_view_matches addr capacity current ->                                                                   (* Require a justification for the update from the shared view. *)
      allowed_update kind current (update current) /\ node_view_matches addr capacity (update current)) ->                        (* Check legality and preserve the node representation. *)
    node_shared_inv N writer_name history_name addr capacity allowed_update -∗                                                    (* Use the shared handle for this node. *)
    node_writer_token writer_name writer_id kind ={E}=∗ node_writer_token writer_name writer_id kind.                             (* Require the writer's token and return it after the update. *)
  Proof.                                                                                                                          (* Prove this rule by tracking the shared resources. *)
    iIntros (Hmask Hupdate) "Hinv Htoken". iEval (rewrite node_shared_inv_unseal) in "Hinv".                                      (* Take the update rule and the writer's resources. *)
    iInv "Hinv" as ">Hbody" "Hclose".                                                                                             (* Borrow the current resources and the obligation to restore them. *)
    iDestruct "Hbody" as (active past current) "(%Hview & Hhistory & Hstatus & _)".                                               (* Get the current history and writer status. *)
    iDestruct (ghost_var_agree with "Hstatus Htoken") as %->.                                                                     (* Identify the active writer by agreement with the shared status. *)
    destruct Hview as [Hview Hpast].                                                                                              (* Separate the current representation from the earlier history proof. *)
    destruct (Hupdate current Hview) as [Hallowed Hnext].                                                                         (* Get the allowed step and the next view's representation. *)
    iMod (mono_list_auth_own_update_app [update current] with "Hhistory") as "[Hhistory _]".                                      (* Append the next view, preserving all prior observations. *)
    iMod ("Hclose" with "[Hhistory Hstatus]") as "_".                                                                             (* Restore the shared resources after this access. *)
    { iNext. iExists (Some (writer_id, kind)), (past ++ [current]), (update current). iFrame.                                     (* Put the extended history and the same active writer back. *)
      iPureIntro. split; first exact Hnext. eapply node_history_append; eauto. }                                                  (* Establish the next representation and extend the legality proof. *)
    done.                                                                                                                         (* Finish after restoring the required resources. *)
  Qed.                                                                                                                            (* Close the proof. *)
End SharedNodeInvariant.                                                                                                          (* Close the section over the Iris context. *)

(* ====================================================================== *)
(** * Part II — Which writer steps can occur between reader loads *)
(* ====================================================================== *)

(** ** 4. Which changes a search can observe between reads *)

(** fast18-hwang.pdf: Sections 3 and 5 describe the slot shifts and the counter that selects a scan direction. An insert moves
    existing pairs right. A delete moves surviving pairs left. The search compares the full counter before accepting its scan. *)

(** search_over_insert_no_aba_generic.rs, search_over_delete.rs, spec.rs, and directional.rs: The reader models distinguish
    a slot with a real pair from a slot that a scan can inspect while a neighboring pointer temporarily masks its key.
    The conditions below are for the abstract histories covered here. They allow nil [LeftmostPtr] and only constrain a query
    in unused key slots through [query_slots_initialized]. The nil-pointer suffix and the bound on masked slots are explicit
    shape conditions. The backward scan will also need a bound for the count it samples. *)
Local Abbreviation reader_view := (FastSpec.State * FastSpec.node_image)%type.                                                (* Keep the logical state and the visible node image together. *)

Definition occupied_slot (image : FastSpec.node_image) (index : nat) : Prop :=                                                (* Recognize a slot with a non-nil right pointer. *)
  exists ptr, read_right_ptr image index = Some ptr /\ ptr <> null.                                                           (* Use the actual pointer read from the slot. *)

Definition slot_binding (image : FastSpec.node_image) (index : nat) (key : w64) (ptr : loc) : Prop :=                         (* Recognize a key and pointer that are valid together in one slot. *)
  exists left, read_slot_key image index = Some key /\                                                                        (* Read the key and choose its left neighbor in the same image. *)
    read_right_ptr image index = Some ptr /\ ptr <> null /\                                                                   (* Require the right pointer to be the non-nil data pointer. *)
    read_left_ptr image index = Some left /\ left <> ptr.                                                                     (* A pair is visible when its neighboring pointers differ. *)

Definition initialized_slot (image : FastSpec.node_image) (index : nat) : Prop :=                                             (* Recognize a slot whose key participates in the scan's ordering facts. *)
  occupied_slot image index /\                                                                                                (* An initialized slot is occupied. *)
  ((exists key ptr, slot_binding image index key ptr) \/ occupied_slot image (S index)).                                      (* It holds a visible pair or has a following occupied slot. *)

Definition masked_slot (image : FastSpec.node_image) (index : nat) : Prop :=                                                  (* Recognize a key masked by equal non-nil pointers. *)
  exists ptr, ptr <> null /\ read_left_ptr image index = Some ptr /\ read_right_ptr image index = Some ptr.                   (* Read the same non-nil pointer on both sides. *)

Definition reader_view_wf (view : reader_view) : Prop :=                                                                      (* Collect the shape facts used by the scan proofs. *)
  let image := snd view in                                                                                                    (* Apply the slot conditions to the visible part of the view. *)
  node_image_represents image (fst view) /\                                                                                   (* Relate the visible image to the logical pairs using Section 2. *)
  (exists index, read_right_ptr image index = Some null) /\                                                                   (* Require an actual nil sentinel. *)
  (forall i j, (i <= j)%nat -> read_right_ptr image i = Some null ->                                                          (* Check every slot at or after a nil right pointer. *)
    ~ occupied_slot image j) /\                                                                                               (* The suffix after the sentinel has no occupied slots. *)
  (forall i j ki kj, (i < j)%nat -> initialized_slot image i -> initialized_slot image j ->                                   (* Compare two initialized slots in index order. *)
    read_slot_key image i = Some ki -> read_slot_key image j = Some kj -> (uint.Z ki <= uint.Z kj)%Z) /\                      (* Their unsigned key values must be in ascending order. *)
  (forall i j, masked_slot image i -> masked_slot image j -> i = j).                                                          (* A shift may leave at most one masked slot. *)

Definition query_slots_initialized (history : list reader_view) (key : w64) : Prop :=                                         (* State the separate condition on stale keys for a particular query. *)
  forall time view index, history !! time = Some view ->                                                                      (* Look at a sampled image of this history. *)
    (index < (fst view).(FastSpec.node_capacity))%nat -> read_slot_key (snd view) index = Some key ->                         (* Check every key slot the reader may inspect, including unused ones. *)
    initialized_slot (snd view) index.                                                                                        (* A slot containing the query must be initialized in that image. *)

(** The forward rule says separately what happens to a surviving pair and to the words in a slot. The latter matters when
    the reader loads the two parts of a record at different times. The backward rule uses the same ordering in reverse. *)

Record insert_image_progress (before after : FastSpec.node_image) : Prop := {                                                 (* Describe the changes permitted while the direction stays forward. *)
  insert_leftmost_unchanged : read_left_ptr before O = read_left_ptr after O;                                                 (* Keep the pointer to the left of slot zero fixed. *)
  insert_occupied_persists : forall i, occupied_slot before i -> occupied_slot after i;                                       (* An occupied slot stays occupied during this interval. *)
  insert_initialized_persists : forall i, initialized_slot before i -> initialized_slot after i;                              (* An initialized slot keeps its status. *)
  insert_binding_moves_right : forall i key ptr, slot_binding before i key ptr ->                                             (* Keep every earlier visible pair. *)
    exists j, (i <= j)%nat /\ slot_binding after j key ptr;                                                                   (* Its new slot is at or to the right of its old slot. *)
  insert_key_decreases : forall i old_key new_key, initialized_slot before i ->                                               (* Compare the old and new key of an initialized slot. *)
    read_slot_key before i = Some old_key -> read_slot_key after i = Some new_key ->                                          (* Use the words read at that same slot in each image. *)
    (uint.Z new_key <= uint.Z old_key)%Z                                                                                      (* The slot key can stay the same or decrease. *)
}.                                                                                                                            (* Close the set of forward progress rules. *)

Lemma insert_image_progress_refl image : insert_image_progress image image.                                                   (* Allow a reader to take two samples with no intervening update. *)
Proof.                                                                                                                        (* Prove the rule from the current hypotheses. *)
  constructor; try reflexivity; try tauto.                                                                                    (* An unchanged image preserves its header and slot properties. *)
  - intros i key ptr Hbinding. exists i. auto.                                                                                (* The same pair is still in the same slot. *)
  - intros i old_key new_key _ Hold Hnew. rewrite Hold in Hnew. inversion Hnew. lia.                                          (* Two reads of this slot in one image give the same key. *)
Qed.                                                                                                                          (* Close the proof. *)

Lemma insert_image_progress_trans a b c :                                                                                     (* Combine two forward changes that occur between reader samples. *)
  insert_image_progress a b -> insert_image_progress b c -> insert_image_progress a c.                                        (* The combined interval follows the same forward rules. *)
Proof.                                                                                                                        (* Prove the rule from the current hypotheses. *)
  intros Hab Hbc. constructor.                                                                                                (* Prove each rule for the combined interval. *)
  - rewrite (insert_leftmost_unchanged _ _ Hab). exact (insert_leftmost_unchanged _ _ Hbc).                                   (* The header pointer stays fixed across both changes. *)
  - intros i Hoccupied. apply (insert_occupied_persists _ _ Hbc), (insert_occupied_persists _ _ Hab), Hoccupied.              (* An occupied slot stays occupied through the intermediate image. *)
  - intros i Hinitialized. apply (insert_initialized_persists _ _ Hbc), (insert_initialized_persists _ _ Hab), Hinitialized.  (* An initialized slot stays initialized through both changes. *)
  - intros i key ptr Hbinding.                                                                                                (* Track the exact pair across the two moves. *)
    destruct (insert_binding_moves_right _ _ Hab i key ptr Hbinding) as (j & Hij & Hj).                                       (* Find the pair's slot after the first move. *)
    destruct (insert_binding_moves_right _ _ Hbc j key ptr Hj) as (k & Hjk & Hk).                                             (* Find where that same pair goes after the second move. *)
    exists k. split; [lia|exact Hk].                                                                                          (* Both moves go right or stay put, so the combined move does too. *)
  - intros i old_key new_key Hinitialized Hold Hnew.                                                                          (* Compare keys through the intermediate slot. *)
    pose proof (insert_occupied_persists _ _ Hab i (proj1 Hinitialized)) as (ptr & Hptr & _).                                 (* That slot remains occupied after the first change. *)
    unfold read_right_ptr in Hptr.                                                                                            (* A right-pointer read uses the same record lookup as a key read. *)
    destruct (nth_error b.(FastSpec.image_records) i) as [record|] eqn:Hslot; simpl in Hptr; last discriminate.               (* Find the record in the intermediate image. *)
    assert (read_slot_key b i = Some record.(fast.Record.Key')) as Hmiddle by                                                 (* Identify its key as the intermediate value. *)
      (unfold read_slot_key; now rewrite Hslot).                                                                              (* Use the recorded lookup for the key read. *)
    pose proof (insert_key_decreases _ _ Hab i _ _ Hinitialized Hold Hmiddle).                                                (* The first change can only lower the key. *)
    pose proof (insert_key_decreases _ _ Hbc i _ _ (insert_initialized_persists _ _ Hab i Hinitialized) Hmiddle Hnew).        (* The second change can only lower it again. *)
    lia.                                                                                                                      (* Combine the order bounds. *)
Qed.                                                                                                                          (* Close the proof. *)

Definition writer_kind_at (counter : w64) : writer_kind :=                                                                    (* Choose the writer direction from the full counter. *)
  if Z.even (uint.Z counter) then InsertWriter else DeleteWriter.                                                             (* Even means insert and odd means delete. *)

Definition direction_progress (kind : writer_kind) (before after : reader_view) : Prop :=                                     (* Select the progress rule for a particular direction. *)
  match kind with                                                                                                             (* Choose the rule for the writer's operation. *)
  | InsertWriter => insert_image_progress (snd before) (snd after)                                                            (* During insert, pairs persist at the same or higher indices. *)
  | DeleteWriter => insert_image_progress (snd after) (snd before)                                                            (* Read the rule backward so surviving pairs came from the same or higher indices. *)
  end.                                                                                                                        (* Close the cases for the two writer kinds. *)

Lemma direction_progress_refl kind view : direction_progress kind view view.                                                  (* Allow zero writer steps in either direction. *)
Proof. destruct kind; apply insert_image_progress_refl. Qed.                                                                  (* Both directions inherit the unchanged-image rule. *)

Lemma direction_progress_trans kind a b c :                                                                                   (* Combine steps within either fixed direction. *)
  direction_progress kind a b -> direction_progress kind b c -> direction_progress kind a c.                                  (* The endpoints of the interval satisfy the same directional rule. *)
Proof. destruct kind; cbn; intros Hab Hbc; eapply insert_image_progress_trans; eassumption. Qed.                              (* Use the forward composition proof in the appropriate order. *)

Definition view_counter (view : reader_view) : w64 := read_search_direction (snd view).                                       (* Read the full direction word from the visible image. *)

Definition writer_logical_effect (kind : writer_kind) (before after : FastSpec.State) : Prop :=                               (* Describe the possible change to the logical pairs in one update. *)
  after = before \/                                                                                                           (* Shifts and metadata changes may preserve the entire abstract state. *)
  match kind with                                                                                                             (* Choose the rule for the writer's operation. *)
  | InsertWriter => exists key ptr, FastSpec.step (FastSpec.FASTInsert before.(FastSpec.node_addr) key ptr) before true after (* An insert can add one fresh pair under the shared API. *)
  | DeleteWriter => exists key, FastSpec.step (FastSpec.FASTDelete before.(FastSpec.node_addr) key) before true after         (* A delete can remove one existing pair under the shared API. *)
  end.                                                                                                                        (* Close the cases for the two writer kinds. *)

(** [allowed_writer_update] supplies the relation used by Section 3's invariant. A direction change advances the unsigned
    counter without wraparound and publishes the new direction before that direction's record changes. The model gives the
    permitted changes. Section 5 must justify them for the modeled writers. *)

Inductive allowed_writer_update (kind : writer_kind) : reader_view -> reader_view -> Prop :=                                  (* State the relation used for one published writer update. *)
| update_within_direction before after :                                                                                      (* Allow a step under the already published counter. *)
    reader_view_wf before -> reader_view_wf after ->                                                                          (* Both endpoint images must satisfy the reader's shape conditions. *)
    writer_logical_effect kind (fst before) (fst after) ->                                                                    (* Only the corresponding shared operation can change the logical state. *)
    view_counter after = view_counter before ->                                                                               (* Keep the full counter fixed during this update. *)
    writer_kind_at (view_counter before) = kind ->                                                                            (* The current counter must permit this writer kind. *)
    direction_progress kind before after ->                                                                                   (* Require the physical changes to follow that direction. *)
    allowed_writer_update kind before after                                                                                   (* This view change is permitted by the model. *)
| publish_direction before after :                                                                                            (* Allow a writer to publish a new direction. *)
    reader_view_wf before -> reader_view_wf after ->                                                                          (* Both endpoint images must satisfy the reader's shape conditions. *)
    (uint.Z (view_counter after) = uint.Z (view_counter before) + 1)%Z ->                                                     (* Advance the full counter by one with no wraparound. *)
    writer_kind_at (view_counter after) = kind ->                                                                             (* The published counter selects the upcoming writer kind. *)
    fst after = fst before ->                                                                                                 (* Publishing leaves the logical state unchanged. *)
    (snd after).(FastSpec.image_records) = (snd before).(FastSpec.image_records) ->                                           (* Publishing leaves the record slots unchanged. *)
    read_left_ptr (snd after) O = read_left_ptr (snd before) O ->                                                             (* The leftmost pointer stays unchanged during publication. *)
    read_count (snd after) = read_count (snd before) ->                                                                       (* The count stays unchanged during publication. *)
    allowed_writer_update kind before after.                                                                                  (* This view change is permitted by the model. *)

Lemma writer_update_counter_le kind before after :                                                                            (* A permitted update cannot decrease the unsigned counter. *)
  allowed_writer_update kind before after ->                                                                                  (* This view change is permitted by the model. *)
  (uint.Z (view_counter before) <= uint.Z (view_counter after))%Z.                                                            (* Compare the counter values as unsigned integers. *)
Proof.                                                                                                                        (* Prove the rule from the current hypotheses. *)
  destruct 1 as [before after _ _ _ Hsame | before after _ _ Hinc].                                                           (* Split into an update in one direction and a direction change. *)
  - rewrite Hsame. lia.                                                                                                       (* A step in the same direction keeps the counter equal. *)
  - lia.                                                                                                                      (* The published counter advances by one. *)
Qed.                                                                                                                          (* Close the proof. *)

Lemma stable_writer_update_direction kind before after :                                                                      (* Identify the rule for a step with equal counter samples. *)
  allowed_writer_update kind before after ->                                                                                  (* This view change is permitted by the model. *)
  view_counter before = view_counter after ->                                                                                 (* Compare the entire sampled counter word. *)
  direction_progress (writer_kind_at (view_counter before)) before after.                                                     (* The observed counter selects the applicable direction. *)
Proof.                                                                                                                        (* Prove the rule from the current hypotheses. *)
  destruct 1 as [before after _ _ _ Hsame Hkind Hprogress | before after _ _ Hinc]; intros Heq.                               (* Check the two ways the allowed update could have occurred. *)
  - now rewrite Hkind.                                                                                                        (* The unchanged counter names the writer's direction. *)
  - exfalso. rewrite Heq in Hinc. lia.                                                                                        (* Equal counter words exclude a publication step. *)
Qed.                                                                                                                          (* Close the proof. *)

(** MailAPI.v, MailAPILemmas.v, and MailTriples.v: Mailboat keeps the state from an earlier observation while another operation
    may take steps before the next one. [deliver_start_step_inv_do], [deliver_end_step_inv], and [pickup_refinement] illustrate
    the two ends of such intervals. Here each sampled index refers to the same history owned by Section 3's shared invariant. *)

Lemma writer_history_adjacent allowed history :                                                                               (* Extract the permitted update between adjacent history entries. *)
  node_history_steps allowed history ->                                                                                       (* Use the history maintained by the Section 3 invariant. *)
  forall index before after, history !! index = Some before -> history !! (S index) = Some after ->                           (* Look up the two adjacent views in that history. *)
    exists kind, allowed kind before after.                                                                                   (* Some writer kind justifies the update. *)
Proof.                                                                                                                        (* Prove the rule from the current hypotheses. *)
  intros Hhistory. induction Hhistory as [initial|past current next kind Hpast IH Hstep].                                     (* Inspect the history one appended entry at a time. *)
  - intros [|index] before after Hbefore Hafter; discriminate.                                                                (* A one-entry history has no adjacent pair. *)
  - intros index before after Hbefore Hafter.                                                                                 (* Take the two lookups after the last append. *)
    destruct (Nat.lt_ge_cases (S index) (length (past ++ [current]))) as [Hinside|Hlast].                                     (* Check whether both entries belong to the previous prefix. *)
    + rewrite lookup_app_l in Hbefore; last lia.                                                                              (* The first lookup stays in the prefix. *)
      rewrite lookup_app_l in Hafter; last lia.                                                                               (* The second lookup also stays in the prefix. *)
      eapply IH; eassumption.                                                                                                 (* Use the permitted update already proved for that prefix. *)
    + pose proof (lookup_lt_Some _ _ _ Hafter) as Hlength.                                                                    (* The second lookup must lie inside the extended history. *)
      rewrite length_app in Hlength. simpl in Hlength.                                                                        (* The append added just one entry. *)
      assert (S index = length (past ++ [current])) as Hend by lia.                                                           (* The second lookup is exactly at the appended entry. *)
      assert (index = length past) as Hindex by (rewrite length_app in Hend; simpl in Hend; lia).                             (* The first lookup is the last view of the old prefix. *)
      rewrite lookup_app_l in Hbefore; last lia.                                                                              (* Read the first entry from the old prefix. *)
      rewrite (lookup_app_r past [current] index) in Hbefore; last lia.                                                       (* Reduce the lookup of the old prefix's last entry. *)
      rewrite Hindex Nat.sub_diag in Hbefore.                                                                                 (* The predecessor is at offset zero in its final singleton. *)
      rewrite (lookup_app_r (past ++ [current]) [next] (S index)) in Hafter; last lia.                                        (* Reduce the lookup of the newly appended entry. *)
      rewrite Hend Nat.sub_diag in Hafter.                                                                                    (* The appended view is at offset zero in its singleton. *)
      simpl in Hbefore. simpl in Hafter. inversion Hbefore. inversion Hafter. subst. eauto.                                   (* Identify the two views and use the final update. *)
Qed.                                                                                                                          (* Close the proof. *)

Lemma writer_history_counter_le history first last before after :                                                             (* Compare the counter at any two ordered history indices. *)
  node_history_steps allowed_writer_update history ->                                                                         (* Use a history of the permitted insert and delete changes. *)
  (first <= last)%nat ->                                                                                                      (* The second read may come after any number of writer steps. *)
  history !! first = Some before -> history !! last = Some after ->                                                           (* Use two views taken from this same history. *)
  (uint.Z (view_counter before) <= uint.Z (view_counter after))%Z.                                                            (* Compare the counter values as unsigned integers. *)
Proof.                                                                                                                        (* Prove the rule from the current hypotheses. *)
  intros Hhistory Horder. revert before after.                                                                                (* Induct on the distance between the two observations. *)
  induction Horder as [|last Horder IH]; intros before after Hbefore Hafter.                                                  (* Treat a repeat read and a read after another step separately. *)
  - rewrite Hbefore in Hafter. inversion Hafter. lia.                                                                         (* Two lookups at the same index return the same view. *)
  - pose proof (lookup_lt_Some _ _ _ Hafter) as Hlast.                                                                        (* The ending lookup establishes a bound in the history. *)
    assert (last < length history)%nat as Hmiddle by lia.                                                                     (* The view just before the ending read is also in bounds. *)
    destruct (lookup_lt_is_Some_2 history last Hmiddle) as (middle & Hlookup).                                                (* Fetch that intermediate view. *)
    destruct (writer_history_adjacent _ _ Hhistory last middle after Hlookup Hafter) as (kind & Hstep).                       (* Identify the last permitted writer step. *)
    pose proof (IH before middle Hbefore Hlookup).                                                                            (* The counter cannot decrease up to the intermediate view. *)
    pose proof (writer_update_counter_le _ _ _ Hstep). lia.                                                                   (* The counter cannot decrease on the last step either. *)
Qed.                                                                                                                          (* Close the proof. *)

Lemma stable_counter_interval history first last before after :                                                               (* Collapse a whole interval when the reader samples the same counter. *)
  node_history_steps allowed_writer_update history ->                                                                         (* Use a history of the permitted insert and delete changes. *)
  (first <= last)%nat ->                                                                                                      (* The second read may come after any number of writer steps. *)
  history !! first = Some before -> history !! last = Some after ->                                                           (* Use two views taken from this same history. *)
  view_counter before = view_counter after ->                                                                                 (* Compare the entire sampled counter word. *)
  direction_progress (writer_kind_at (view_counter before)) before after.                                                     (* The observed counter selects the applicable direction. *)
Proof.                                                                                                                        (* Prove the rule from the current hypotheses. *)
  intros Hhistory Horder. revert before after.                                                                                (* Induct on the distance between the two observations. *)
  induction Horder as [|last Horder IH]; intros before after Hbefore Hafter Hsame.                                            (* Treat a repeat read and a read after another step separately. *)
  - rewrite Hbefore in Hafter. inversion Hafter. apply direction_progress_refl.                                               (* Two lookups at the same index return the same view. *)
  - pose proof (lookup_lt_Some _ _ _ Hafter) as Hlast.                                                                        (* The ending lookup establishes a bound in the history. *)
    assert (last < length history)%nat as Hmiddle by lia.                                                                     (* The view just before the ending read is also in bounds. *)
    destruct (lookup_lt_is_Some_2 history last Hmiddle) as (middle & Hlookup).                                                (* Fetch that intermediate view. *)
    destruct (writer_history_adjacent _ _ Hhistory last middle after Hlookup Hafter) as (kind & Hstep).                       (* Identify the last permitted writer step. *)
    pose proof (writer_history_counter_le _ _ _ _ _ Hhistory Horder Hbefore Hlookup).                                         (* Bound the intermediate counter using the ordered history. *)
    pose proof (writer_update_counter_le _ _ _ Hstep) as Hmiddle_to_end.                                                      (* The counter cannot decrease on the last step either. *)
    rewrite <- Hsame in Hmiddle_to_end.                                                                                       (* Use the starting counter as the upper bound too. *)
    assert (view_counter before = view_counter middle) as Hprefix by (apply word.unsigned_inj; lia).                          (* The intermediate counter equals both endpoints. *)
    pose proof (IH before middle Hbefore Hlookup Hprefix) as Hprogress.                                                       (* Apply the selected direction's rule through the earlier prefix. *)
    assert (view_counter middle = view_counter after) as Hsuffix by congruence.                                               (* The last step also has an unchanged counter. *)
    pose proof (stable_writer_update_direction _ _ _ Hstep Hsuffix) as Hfinal.                                                (* Obtain the directional rule for the last step. *)
    rewrite <- Hprefix in Hfinal. eapply direction_progress_trans; eassumption.                                               (* Compose both pieces under the same direction. *)
Qed.                                                                                                                          (* Close the proof. *)

Lemma stable_counter_between history first last time before after middle :                                                    (* Show that every intervening read sees the same counter. *)
  node_history_steps allowed_writer_update history ->                                                                         (* Use a history of the permitted insert and delete changes. *)
  (first <= time <= last)%nat ->                                                                                              (* The intermediate sample lies between the endpoint reads. *)
  history !! first = Some before -> history !! time = Some middle -> history !! last = Some after ->                          (* Look up all three views in the same history. *)
  view_counter before = view_counter after ->                                                                                 (* Compare the entire sampled counter word. *)
  view_counter middle = view_counter before.                                                                                  (* The counter is constant at this sampled position. *)
Proof.                                                                                                                        (* Prove the rule from the current hypotheses. *)
  intros Hhistory [Hfirst Hlast] Hbefore Hmiddle Hafter Hsame.                                                                (* Use the interval bounds and both endpoint samples. *)
  pose proof (writer_history_counter_le _ _ _ _ _ Hhistory Hfirst Hbefore Hmiddle).                                           (* Bound the intermediate counter using the ordered history. *)
  pose proof (writer_history_counter_le _ _ _ _ _ Hhistory Hlast Hmiddle Hafter) as Hmiddle_to_end.                           (* Bound the intermediate counter using the ordered history. *)
  rewrite <- Hsame in Hmiddle_to_end. apply word.unsigned_inj. lia.                                                           (* Use the starting counter as the upper bound too. *)
Qed.                                                                                                                          (* Close the proof. *)

(** MailHeap.v, MailRefinement.v, and perennial_sosp2019.pdf: A read is justified against the state at its own step.
    Section 3's [node_observed_in_history] gives the indexed lookup. The rule below uses it to recover a timed read for
    the abstract search. The positions are indices in the published history. Two reads may use the same index. *)

Lemma observed_value_at_history_index {A} (history : list reader_view) invoke_time return_time time view image_at             (* Connect an indexed observation to Section 3's timed-read predicate. *)
    (read_value : FastSpec.node_image -> A) value :                                                                           (* Choose which field or slot read the reader made. *)
  (forall index entry, history !! index = Some entry -> image_at index = snd entry) ->                                        (* Relate the image at each observed time to its history entry. *)
  history !! time = Some view ->                                                                                              (* Use the entry at this particular observation's index. *)
  (invoke_time <= time <= return_time)%nat ->                                                                                 (* The observation lies within the same search call. *)
  read_value (snd view) = value ->                                                                                            (* Read the field from this view. *)
  search_observed image_at invoke_time return_time time read_value value.                                                     (* Retain this value as a timed observation for the search proof. *)
Proof.                                                                                                                        (* Prove the rule from the current hypotheses. *)
  intros Himages Hlookup Hbounds Hvalue. split; first exact Hbounds.                                                          (* Keep the call bounds and identify the image being read. *)
  rewrite (Himages time view Hlookup). exact Hvalue.                                                                          (* The timed read uses the same image as the lookup. *)
Qed.                                                                                                                          (* Close the proof. *)

(** ** 5. Checking the writer stores against the interference model *)

(** fast.go / generated/fast_bugfree.v: FASTInsert copies records to the right before installing the new pair. FASTDelete first writes the
    left pointer into the slot being deleted and then shifts records left. FAST '18 §§3.3, 3.5, and 5 explain those two orders.
    At slot zero, both writers can copy a nil [LeftmostPtr] while a later slot still has a non-nil pointer. *)

(** MailAPI.v, MailAPILemmas.v, and MailTriples.v: Mailboat takes the abstract delivery step at the link and the abstract delete
    step at removal. Its proofs distinguish intermediate work from the change to abstract contents. [writer_logical_effect]
    makes the corresponding distinction here using [FastSpec.step]. *)

(** MailHeap.v, MailRefinement.v, and Durability.v: Use the existing field ownership and one-store triples to establish the exact
    image left by an assignment. A store extends the reader history only if that image satisfies [allowed_writer_update].
    The writer holds the exclusive mutex token for these steps. The current store triples describe its local permissions. *)

(** spec.rs and shift.rs: The Verus writer proof checks all intermediate images as well as the completed update. The lemmas
    below check the visible stores. The failure cases exhibit a particular rejected image instead of assuming all stores pass. *)

Require Durability.                                                                                                 (* Reuse the word-store function, heap ownership, and Perennial store triples. *)
From New.golang Require Import theory.                                                                              (* Use the typed Goose expressions and weakest-precondition tactics. *)
From New.proof.sync_proof Require Import mutex.                                                                     (* Use the generated mutex type for the example node headers. *)

Lemma leading_nil_rejects_reader_view state image index ptr :                                                       (* Identify exactly why an early nil cannot be covered by Section 4. *)
  read_right_ptr image O = Some null ->                                                                             (* The first slot is nil. *)
  read_right_ptr image (S index) = Some ptr ->                                                                      (* A later slot is still occupied. *)
  ptr ≠ null ->                                                                                                     (* The later pointer names a live value. *)
  ¬ reader_view_wf (state, image).                                                                                  (* The required nil suffix fails regardless of the logical state offered. *)
Proof.                                                                                                              (* Apply the nil-suffix requirement to the two slots. *)
  intros Hfirst Hlater Hptr (_ & _ & Hsuffix & _).                                                                  (* Extract the check on slots following a nil pointer. *)
  apply (Hsuffix O (S index)); [lia|exact Hfirst|].                                                                 (* After slot zero, occupied slots are forbidden. *)
  exists ptr. auto.                                                                                                 (* The later slot contradicts that requirement. *)
Qed.                                                                                                                (* This is a failure of the image condition itself. *)

Lemma first_nil_writer_store before after :                                                                         (* Compute the observations immediately after a nil pointer store at slot zero. *)
  Durability.apply_node_word_store before (Durability.StorePointer O null) = Some after ->                          (* Apply the image update for this exact assignment. *)
  read_right_ptr after O = Some null /\                                                                             (* The first pointer read sees nil. *)
  (forall index, read_right_ptr after (S index) = read_right_ptr before (S index)) /\                               (* All subsequent pointer reads are unchanged. *)
  FastSpec.valid_pairs after.(FastSpec.image_node).(fast.Node.LeftmostPtr') after.(FastSpec.image_records) = nil.   (* The shared decoder stops at the first slot. *)
Proof.                                                                                                              (* Expand the store on the head of the record array. *)
  destruct before as [header [|first rest]]; intros Hstore; first discriminate.                                     (* An empty backing array cannot accept a store at zero. *)
  injection Hstore as <-.                                                                                           (* The result is the same image with the head pointer replaced. *)
  split; first reflexivity.                                                                                         (* Read back the new nil pointer. *)
  split; first reflexivity.                                                                                         (* The list after the head is unchanged. *)
  apply FastSpec.valid_pairs_nil_right_pointer. reflexivity.                                                        (* Apply the shared decoder rule to the new head. *)
Qed.                                                                                                                (* An occupied later slot can survive the store even though the decoder stops. *)

Lemma first_nil_writer_store_rejected kind before_view after_state before_image after_image index ptr :             (* Reject the same store for either writer kind. *)
  Durability.apply_node_word_store before_image (Durability.StorePointer O null) = Some after_image ->              (* This is the writer's one pointer assignment. *)
  read_right_ptr before_image (S index) = Some ptr ->                                                               (* A later pointer was present before the assignment. *)
  ptr ≠ null ->                                                                                                     (* The later slot was occupied. *)
  ¬ allowed_writer_update kind before_view (after_state, after_image).                                              (* Neither Section 4 writer rule admits this after-image. *)
Proof.                                                                                                              (* Derive the nil-suffix contradiction from the post-store observations. *)
  intros Hstore Hlater Hptr Hupdate.                                                                                (* Take the computed store and the claimed accepted update. *)
  destruct (first_nil_writer_store _ _ Hstore) as (Hfirst & Hsuffix & _).                                           (* Get the first nil and the unchanged later pointers. *)
  assert (~ reader_view_wf (after_state, after_image)) as Hbad.                                                     (* Rule out every reader view using that physical image. *)
  { apply (leading_nil_rejects_reader_view after_state after_image index ptr); first exact Hfirst.                  (* Use slot zero as the first nil pointer. *)
    - rewrite Hsuffix. exact Hlater.                                                                                (* The later slot keeps its old non-nil pointer. *)
    - exact Hptr. }                                                                                                 (* That pointer witnesses an occupied slot after the nil. *)
  inversion Hupdate; subst; contradiction.                                                                          (* Both constructors require a well-formed after-image. *)
Qed.                                                                                                                (* A change to the logical contents cannot repair this image. *)

Local Lemma unchanged_record_reads_progress before after :                                                          (* Prove directional progress for stores that leave record reads alone. *)
  read_left_ptr before O = read_left_ptr after O ->                                                                 (* The leftmost pointer is unchanged. *)
  before.(FastSpec.image_records) = after.(FastSpec.image_records) ->                                               (* The keys and right pointers are unchanged. *)
  insert_image_progress before after.                                                                               (* This satisfies the slot rules in the forward direction. *)
Proof.                                                                                                              (* Compare the relevant parts of the headers and the records. *)
  destruct before as [[left1 lock1 sibling1 slice1 count1 cap1 flag1] records1].                                    (* Expose the first header for its projections. *)
  destruct after as [[left2 lock2 sibling2 slice2 count2 cap2 flag2] records2].                                     (* Expose the second header in the same way. *)
  cbn. intros Hleft ->. injection Hleft as ->.                                                                      (* Equalize the records and the stored leftmost pointer. *)
  constructor; try reflexivity; try tauto.                                                                          (* Slot occupancy and initialization are the same. *)
  - intros index key ptr Hbinding. exists index. auto.                                                              (* The exact pair remains in its original slot. *)
  - intros index old_key new_key _ Hold Hnew.                                                                       (* The two reads come from the same record list. *)
    unfold read_slot_key in Hold. unfold read_slot_key in Hnew.                                                     (* Reduce both reads to lookups in that list. *)
    rewrite Hold in Hnew. inversion Hnew. lia.                                                                      (* The slot key is unchanged and hence satisfies the ordering rule. *)
Qed.                                                                                                                (* A count store is one use of this observation. *)

Lemma writer_count_store_allowed kind state before after count :                                                    (* Certify a count-only store under the current writer direction. *)
  reader_view_wf (state, before) ->                                                                                 (* Start from an image admitted by the reader model. *)
  writer_kind_at (read_search_direction before) = kind ->                                                           (* The active writer follows the published direction. *)
  Durability.apply_node_word_store before (Durability.StoreCount count) = Some after ->                             (* Compute the exact new count field. *)
  allowed_writer_update kind (state, before) (state, after).                                                        (* This store preserves the logical contents and slot observations. *)
Proof.                                                                                                              (* Reuse the old view's shape and the unchanged-record proof. *)
  destruct before as [[left lock sibling slots old_count capacity direction] records].                              (* Expose the count and the unchanged fields. *)
  intros Hwf Hkind Hstore. injection Hstore as <-.                                                                  (* Substitute the image with the updated count. *)
  apply update_within_direction.                                                                                    (* Use the rule for an update under the current counter. *)
  - exact Hwf.                                                                                                      (* The before-image is well-formed. *)
  - exact Hwf.                                                                                                      (* The reader's shape checks ignore the count. *)
  - left. reflexivity.                                                                                              (* The logical state is unchanged. *)
  - reflexivity.                                                                                                    (* The direction counter is unchanged. *)
  - exact Hkind.                                                                                                    (* Use the same active writer direction. *)
  - destruct kind; apply unchanged_record_reads_progress; reflexivity.                                              (* Reading the records in either direction gives the same values. *)
Qed.                                                                                                                (* Scan-specific requirements on a sampled count are checked separately. *)

Lemma writer_direction_store_allowed kind state before after :                                                      (* Certify publication of a new direction by one counter store. *)
  reader_view_wf (state, before) ->                                                                                 (* Start from an admitted reader image. *)
  (uint.Z (read_search_direction before) + 1 < 2 ^ 64)%Z ->                                                         (* The increment can be represented without wrapping. *)
  writer_kind_at (word.add (read_search_direction before) (W64 1)) = kind ->                                        (* The new parity selects the writer's kind. *)
  Durability.apply_node_word_store before                                                                           (* Apply the counter assignment from the writer. *)
    (Durability.StoreDirection (word.add (read_search_direction before) (W64 1))) = Some after ->                   (* The generated assignment increments this word by one. *)
  allowed_writer_update kind (state, before) (state, after).                                                        (* Section 4 admits publishing this direction before changing records. *)
Proof.                                                                                                              (* Only the direction word differs after this store. *)
  destruct before as [[left lock sibling slots count capacity direction] records].                                  (* Expose the old counter for the arithmetic check. *)
  intros Hwf Hnowrap Hkind Hstore. injection Hstore as <-.                                                          (* Substitute the header with the new counter. *)
  apply publish_direction.                                                                                          (* Use the rule for publishing a new counter. *)
  - exact Hwf.                                                                                                      (* The before-image is well-formed. *)
  - exact Hwf.                                                                                                      (* The shape checks ignore the counter. *)
  - change (uint.Z direction + 1 < 2 ^ 64)%Z in Hnowrap.                                                            (* Expose the old word in the no-wrap premise. *)
    change (uint.Z (word.add direction (W64 1)) = uint.Z direction + 1)%Z. word.                                    (* The no-wrap bound justifies the unsigned increment. *)
  - exact Hkind.                                                                                                    (* The new counter names the active writer's kind. *)
  - reflexivity.                                                                                                    (* The logical state is unchanged. *)
  - reflexivity.                                                                                                    (* No record moved during publication. *)
  - reflexivity.                                                                                                    (* The leftmost pointer stays fixed. *)
  - reflexivity.                                                                                                    (* The count also stays fixed. *)
Qed.                                                                                                                (* This explicitly states the no-wrap obligation for the writer. *)

(** Original fast.go: FASTInsert could increment the maximum counter and wrap to zero. The fixed writer saturates
    the counter and searches use the mutex at that value. The following lemma describes the old store in isolation. *)

Lemma writer_counter_wrap_rejected kind before_state after_state before_image after_image :                         (* Check the maximum-to-zero publication against Section 4. *)
  read_search_direction before_image = W64 (2 ^ 64 - 1) ->                                                          (* At the initial image the current direction word is exhausted. *)
  Durability.apply_node_word_store before_image                                                                     (* Perform the counter assignment of the writer. *)
    (Durability.StoreDirection (word.add (read_search_direction before_image) (W64 1))) = Some after_image ->       (* The store uses the machine word increment. *)
  ¬ allowed_writer_update kind (before_state, before_image) (after_state, after_image).                             (* No legal update can publish this wrapped word. *)
Proof.                                                                                                              (* The stored word is zero, so the unsigned counter decreases. *)
  intros Hmax Hstore Hupdate.                                                                                       (* Assume this store was accepted as an update. *)
  assert (read_search_direction after_image = W64 0) as Hzero.                                                      (* Compute the direction word just after the store. *)
  { rewrite Hmax in Hstore.                                                                                         (* Replace the old word with its maximum value. *)
    assert (word.add (W64 (2 ^ 64 - 1)) (W64 1) = W64 0) as Hwrap by (vm_compute; reflexivity).                     (* Adding one at the maximum wraps to zero. *)
    rewrite Hwrap in Hstore.                                                                                        (* Identify the assigned word. *)
    destruct before_image as [header records]. injection Hstore as <-. reflexivity. }                               (* Read the counter from the updated header. *)
  pose proof (writer_update_counter_le _ _ _ Hupdate) as Horder.                                                    (* Section 4 requires the unsigned counter to be nondecreasing. *)
  change (uint.Z (read_search_direction before_image) <= uint.Z (read_search_direction after_image))%Z in Horder.   (* Express that order using the two observed words. *)
  rewrite Hmax Hzero in Horder.                                                                                     (* Substitute the maximum word and zero. *)
  change (18446744073709551615 <= 0)%Z in Horder. lia.                                                              (* The resulting integer comparison is impossible. *)
Qed.                                                                                                                (* A proof using Section 4 needs a bound ruling out this wrap. *)

Fixpoint apply_writer_stores (before : FastSpec.node_image) (writes : list Durability.node_word_store) : option FastSpec.node_image := (* Compute the image at a chosen cut in a writer. *)
  match writes with                                                                                                 (* Follow the assignments in program order. *)
  | [] => Some before                                                                                               (* The image is unchanged when there are no more assignments. *)
  | write :: rest =>                                                                                                (* Apply the next field assignment. *)
      match Durability.apply_node_word_store before write with                                                      (* Use the checked image update for one field. *)
      | Some middle => apply_writer_stores middle rest                                                              (* Continue with exactly the image that store produced. *)
      | None => None                                                                                                (* An invalid store index supplies no resulting image. *)
      end                                                                                                           (* Finish the one-store check. *)
  end.                                                                                                              (* Finish the computation for this prefix. *)

Section WriterStoreProofs.                                                                                          (* Verify store fragments with the existing Perennial heap permissions. *)
  Context `{hG : heapGS Σ, !ffi_semantics _ _}.                                                                     (* Supply the standard Goose heap rules. *)
  Context {sem : go.Semantics} {fast_sem : fast.Assumptions}.                                                       (* Use the types and semantics of the generated FAST package. *)
  Collection WriterStoreSemantics := sem + fast_sem.                                                                (* Gather the semantics used by the typed stores. *)
  Local Set Default Proof Using "WriterStoreSemantics".                                                             (* Make these semantics available to the store proof tactics. *)

  Fixpoint writer_stores_expr (addr : loc) (writes : list Durability.node_word_store) : lang.goose_lang.expr :=     (* Turn a list of assignments into Goose expressions in that order. *)
    match writes with                                                                                               (* Build the fragment one assignment at a time. *)
    | [] => (let: <> := #() in #())%E                                                                               (* Return unit once the last assignment has finished. *)
    | write :: rest => (let: <> := Durability.node_word_store_expr addr write in writer_stores_expr addr rest)%E    (* Run the typed store before continuing. *)
    end.                                                                                                            (* This describes the selected fragment of a writer body. *)

  Lemma wp_writer_stores addr writes before after :                                                                 (* Verify a whole fragment by composing the one-store triples. *)
    apply_writer_stores before writes = Some after ->                                                               (* The pure computation supplies the expected final image. *)
    {{{ Durability.node_ownership addr before }}}                                                                   (* The writer owns the node image at the start of the fragment. *)
      writer_stores_expr addr writes                                                                                (* Execute the corresponding typed stores. *)
    {{{ RET #(); Durability.node_ownership addr after }}}.                                                          (* The resulting heap ownership describes the computed image. *)
  Proof.                                                                                                            (* Pass the exact intermediate ownership from one store to the next. *)
    revert before. induction writes as [|write rest IH]; intros before Hstores; cbn in Hstores.                     (* Separate the empty fragment from the first assignment. *)
    - injection Hstores as <-. iIntros (Φ) "Hnode HΦ". simpl. wp_pures. by iApply "HΦ".                             (* With no stores, return the same ownership. *)
    - destruct (Durability.apply_node_word_store before write) as [middle|] eqn:Hwrite; last discriminate.          (* Recover the exact image after the first store. *)
      iIntros (Φ) "Hnode HΦ". cbn [writer_stores_expr].                                                             (* Open the sequential expression for the two pieces. *)
      wp_apply (Durability.wp_node_word_store addr before write middle Hwrite with "Hnode").                        (* Use the existing field-store proof. *)
      iIntros "Hnode". wp_pures.                                                                                    (* Continue with ownership of the intermediate image. *)
      wp_apply (IH middle Hstores with "Hnode").                                                                    (* Verify the remaining assignments from that image. *)
      iIntros "Hnode". by iApply "HΦ".                                                                              (* Return ownership for the final image. *)
  Qed.                                                                                                              (* Every assignment in the fragment has a checked heap effect. *)

  Lemma wp_writer_store_extends_history addr kind past before_state after_state before_image after_image write :    (* Link a certified field assignment to the writer history. *)
    Durability.apply_node_word_store before_image write = Some after_image ->                                       (* Identify what the concrete store changes. *)
    node_history_steps allowed_writer_update (past ++ [(before_state, before_image)]) ->                            (* Use a history ending in the exact before-view. *)
    allowed_writer_update kind (before_state, before_image) (after_state, after_image) ->                           (* Require the computed change to pass Section 4. *)
    {{{ Durability.node_ownership addr before_image }}}                                                             (* The writer owns the image matched by that history entry. *)
      Durability.node_word_store_expr addr write                                                                    (* Execute the typed field assignment. *)
    {{{ RET #(); Durability.node_ownership addr after_image ∗                                                       (* Retain the exact ownership left by the store. *)
        ⌜node_history_steps allowed_writer_update ((past ++ [(before_state, before_image)]) ++ [(after_state, after_image)])⌝ }}}. (* The new view can now be appended to that history. *)
  Proof.                                                                                                            (* Combine the typed store triple with Section 3's history rule. *)
    intros Hstore Hhistory Hupdate. iIntros (Φ) "Hnode HΦ".                                                         (* Take the heap and the separately justified update. *)
    wp_apply (Durability.wp_node_word_store addr before_image write after_image Hstore with "Hnode").               (* Establish the concrete after-image. *)
    iIntros "Hnode". iApply "HΦ". iFrame.                                                                           (* Return ownership and prove the history extension. *)
    iPureIntro.                                                                                                     (* Prove the pure history fact separately from the heap resources. *)
    eapply (node_history_append allowed_writer_update past (before_state, before_image)                             (* Start from the exact last view of the prefix. *)
      (after_state, after_image) kind); eassumption.                                                                (* The certified store provides the new last view. *)
  Qed.                                                                                                              (* A writer proof can use this fact when publishing to the shared invariant. *)

  Local Definition writer_leaf_example (slots : slice.t) (count direction : w64) (records : list fast.Record.t) : FastSpec.node_image := (* Fix a capacity-two leaf for the first-slot examples. *)
    {| FastSpec.image_node := fast.Node.mk null (zero_val sync.Mutex.t) null slots count (W64 2) direction;         (* Start with a nil leftmost pointer and nil sibling. *)
       FastSpec.image_records := records |}.                                                                        (* Use the three slots belonging to this slice. *)

  Local Definition front_insert_prefix (payload : loc) : list Durability.node_word_store :=                         (* Select the stores for inserting below the existing key 40. *)
    [Durability.StorePointer 2 null; Durability.StorePointer 1 payload;                                             (* Move the sentinel and copy the old right pointer. *)
     Durability.StoreKey 1 (W64 40); Durability.StorePointer O null].                                               (* Finish copying key 40 and install the nil leftmost pointer at zero. *)

  Local Definition first_delete_prefix : list Durability.node_word_store :=                                         (* Select the stores for deleting key 20 from the first slot. *)
    [Durability.StoreDirection (W64 1); Durability.StorePointer O null].                                            (* Publish backward scanning and install the nil leftmost pointer at zero. *)

  Lemma wp_front_insert_prefix_rejected addr slots payload :                                                        (* The front-insert assignments produce an image the interference model rejects. *)
    payload ≠ null ->                                                                                               (* Key 40's pointer is non-nil. *)
    let before := writer_leaf_example slots (W64 1) (W64 0)                                                         (* Start with one entry and forward scanning. *)
      [fast.Record.mk (W64 40) payload; fast.Record.mk (W64 0) null; fast.Record.mk (W64 0) null] in                (* Put key 40 in the first slot and leave a spare after the sentinel. *)
    let after := writer_leaf_example slots (W64 1) (W64 0)                                                          (* Stop after copying nil into slot zero, before installing the new pair. *)
      [fast.Record.mk (W64 40) null; fast.Record.mk (W64 40) payload; fast.Record.mk (W64 0) null] in               (* The shifted copy beyond the first nil still has its pointer. *)
    {{{ Durability.node_ownership addr before }}}                                                                   (* Supply ownership for the image from which these assignments run. *)
      writer_stores_expr addr (front_insert_prefix payload)                                                         (* Execute the writes in their generated order on this branch. *)
    {{{ RET #(); Durability.node_ownership addr after ∗ ⌜∀ state, ¬ reader_view_wf (state, after)⌝ }}}.             (* Recover the exact heap and the failed shape condition. *)
  Proof.                                                                                                            (* Reduce the store computation and exhibit the surviving later pointer. *)
    intros Hpayload before after. iIntros (Φ) "Hnode HΦ".                                                           (* Take the seed node ownership and the requested postcondition. *)
    wp_apply (wp_writer_stores addr _ before after with "Hnode"); first reflexivity.                                (* Check the concrete assignments against the computed image. *)
    iIntros "Hnode". iApply "HΦ". iFrame.                                                                           (* Return the image that the writes produced. *)
    iPureIntro. intros state. eapply (leading_nil_rejects_reader_view state after O payload); [reflexivity|reflexivity|exact Hpayload]. (* Slot zero is nil and slot one still holds key 40's pointer. *)
  Qed.                                                                                                              (* The nil-suffix failure occurs before the call installs the new pair. *)

  Lemma wp_first_delete_prefix_rejected addr slots first_payload later_payload :                                    (* The first-delete assignments can leave the same early nil shape. *)
    later_payload ≠ null ->                                                                                         (* The second entry is still occupied after the first is invalidated. *)
    let before := writer_leaf_example slots (W64 2) (W64 0)                                                         (* Start with two entries and the forward counter. *)
      [fast.Record.mk (W64 20) first_payload; fast.Record.mk (W64 40) later_payload; fast.Record.mk (W64 0) null] in (* The deleted key is 20 and key 40 is still present. *)
    let after := writer_leaf_example slots (W64 2) (W64 1)                                                          (* Stop after selecting backward scan and clearing slot zero's pointer. *)
      [fast.Record.mk (W64 20) null; fast.Record.mk (W64 40) later_payload; fast.Record.mk (W64 0) null] in         (* The survivor has yet to be moved left. *)
    {{{ Durability.node_ownership addr before }}}                                                                   (* Supply the heap image used by the writer at this cut. *)
      writer_stores_expr addr first_delete_prefix                                                                   (* Execute the two assignments before the shift. *)
    {{{ RET #(); Durability.node_ownership addr after ∗ ⌜∀ state, ¬ reader_view_wf (state, after)⌝ }}}.             (* This result also violates Section 4's nil suffix. *)
  Proof.                                                                                                            (* Check the two assignments and exhibit the later occupied slot. *)
    intros Hpayload before after. iIntros (Φ) "Hnode HΦ".                                                           (* Take the concrete seed and the required postcondition. *)
    wp_apply (wp_writer_stores addr _ before after with "Hnode"); first reflexivity.                                (* The counter and slot zero's pointer are the only changes. *)
    iIntros "Hnode". iApply "HΦ". iFrame.                                                                           (* Return ownership of the exact intermediate image. *)
    iPureIntro. intros state. eapply (leading_nil_rejects_reader_view state after O later_payload); [reflexivity|reflexivity|exact Hpayload]. (* The later key still has a non-nil pointer. *)
  Qed.                                                                                                              (* The direction counter is already odd when this image becomes visible. *)

End WriterStoreProofs.                                                                                              (* Finish the store-level Perennial proofs. *)

(** The two fragments describe the selected assignments once their operands have been evaluated. A whole-call proof must
    establish the branch conditions and observation points in the generated bodies. Under a model that lets a reader observe
    a completed field store before the next store, these particular after-images cannot be published through Section 3's
    invariant. Safe count and direction stores have the proofs above. The remaining shift and commit cases need their own
    local predicates, including which store realizes [FastSpec.step] and which preserve the logical state. *)

(** For a full insert and a delete of an absent key, [FastSpec.insert_step_full_iff] and [FastSpec.delete_step_missing_iff]
    give the unchanged abstract state. A whole-call proof still has to check any stores before those returns. In particular,
    [FASTRecover] can shift left inside an insert call. Section 6 must justify those cleanup steps and decide how their
    direction is represented when the writer token records the enclosing operation. *)

(** ** 6. Search before cleanup and while cleanup is in progress *)

(** MailRefinement.v: [mail_impl] registers MailServer recovery after a crash. [recv_triple] supplies the resources for resuming ordinary execution
    after spool cleanup. *)

(** Concurrency.v: A FAST search can start after restart before a writer calls [FASTRecover]. State which surviving image, metadata, usable node address,
    and restart assumptions allow that search to begin. In particular, account for the Cnt that a backward reader can observe before a writer repairs it.
    If a writer begins cleanup during a search, prove that its pointer shifts, key writes, sentinel movement, direction changes, and Cnt repair satisfy
    the reader's interference model. [Durability.v] addresses what survives a crash. Here the question is what a returning reader can observe. *)

(* ====================================================================== *)
(** * Part III — Proving the generated reader and using the witness *)
(* ====================================================================== *)

(** ** 7. Forward scan *)

(** MailTriples.v: [pickup_refinement] ties its saved abstract message list to the result of the concrete directory listing and uses
    [wp_readMessage_handle] while reading individual messages. This is the point where the mailbox proof justifies concrete observations. *)

(** fast18-hwang.pdf: Algorithm 3, lines 6–10 (p. 193), scans from slot zero while records[i].ptr is non-nil. On a key match, the comparison is
    written with records[i].ptr on the left and the saved candidate records[i+1].ptr on the right. If they differ, the algorithm rereads the key
    before accepting the candidate. This gives the written operand order. The paper does not give separate load events for the two operands. *)

(** fast.go: For slot i, [key] is Records[i].Key, [right_ptr] is Records[i].Ptr, and [left_ptr] is LeftmostPtr at zero or Records[i-1].Ptr elsewhere.
    The forward loop first reads [right_ptr] to check for nil. After the key, slot zero reads [right_ptr → left_ptr] and later slots read [left_ptr → right_ptr].
    The final [key] reads the same slot again after the pointers compare unequal. The sequences here name the two neighbors used in the comparison.
    The writer mutex protects the forward scan when the direction counter is saturated. *)

(** directional.rs: [scan_forward] stops at N or on a nil [right_ptr]. After the [right_ptr] check, the reads for a hit are
    [key → right_ptr → left_ptr → key]. Verus rereads [key] before testing pointer inequality. A writer can advance between loads. *)

(** Concurrency.v: The fixed reader uses right-before-left order at slot zero and left-before-right elsewhere.
    Prove the sentinel and bounds for the Go loop and justify hits and misses in its actual load order, including interference between pointer reads. *)

(** ** 8. Backward scan *)

(** MailHeap.v: [HeapInv_agree_slice] is an example of obtaining a fact about concrete slice contents from the heap representation. *)

(** fast18-hwang.pdf: Algorithm 3, lines 17–19 (p. 193), starts at node.cnt minus one and scans down through zero. Line 18 omits the body by
    symmetry. The starting index is explicit. The order in which a backward reader loads the two neighboring pointers is unspecified. *)

(** fast.go: [LockFreeSearch] starts at Cnt minus one. The backward reads for a hit are [key → right_ptr → left_ptr → key].
    It rereads [key] only when [right_ptr] is non-nil and differs from [left_ptr]. *)

(** directional.rs: [search] passes the fixed number of key slots N to [scan_backward], which starts at N minus one. The backward reads for a hit
    are [key → left_ptr → right_ptr → key]. Verus rereads [key] before testing the pointers. *)

(** Concurrency.v: Go matches the paper's backward starting index. For example, with five slots and Cnt equal to three, Go starts at index two
    and Verus starts at index four. Prove that the count sampled by Go is safe and that scanning only that range suffices for a miss witness.
    Justify the actual pointer order for hits. Include an empty node and the first and last pairs. *)

(** ** 9. Retrying an attempt and returning a hit or miss *)

(** MailAPI.v: [Pickup_End] takes the messages chosen by the earlier pickup step as its argument. *)

(** MailAPILemmas.v: [pickup_step_inv] and [pickup_end_step_inv] provide the mailbox facts needed at the two abstract pickup steps. *)

(** MailTriples.v: [pickup_refinement] takes the abstract start step when the directory listing finishes. It later justifies the returned message
    slice against that snapshot despite intervening deliveries. *)

(** Concurrency.v: Prove that [LockFreeSearch] discards the partial result and retries when the ending SearchDirFlag differs from the starting
    value. It compares the full counter. If the values match, justify that the accepted attempt satisfies the corresponding directional rules.
    For a hit, give one instant when the exact key and returned pointer occurred together. For a miss, give one instant when the key was absent
    everywhere in the decoded sequence. Seeing different slots empty at different times does not establish this. Show that the witness falls within
    the original call, including after retries, and that the sibling component of the returned result is nil in the single-node scope.

    In directional.rs the finite trace has a sufficiently long suffix with a stable direction counter to prove termination. The goal here concerns
    searches that return. Record an additional progress assumption separately if claiming that a search eventually returns. *)

(** ** 10. The final single-node concurrency theorem *)

(** MailRefinement.v: [refinement_base_triples] brings the concrete operation proofs together through [compile_mail_base]. [exec_inv_source_ctx]
    recovers the abstract execution context from the shared invariant. [mail_crash_refinement_seq] uses additional crash and recovery obligations
    to produce Mailboat's whole-library conclusion. *)

(** Concurrency.v: Combine the proof that the actual writers generate allowed observations with the proof of both reader branches and the retry loop.
    For each covered execution of the generated [LockFreeSearch] that returns, exhibit a state during the call where its result satisfies the
    [FastSpec.v] search step. State the access, memory, interference, and restart hypotheses still required. The claim concerns the returned search
    answer under overlapping operations. A later combined refinement would have to use this witness and the durability guarantee in the same execution. *)
