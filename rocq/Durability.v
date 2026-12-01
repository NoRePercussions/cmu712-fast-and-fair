(** At every possible crash point during an insert or delete, the durable node
    must decode to either its complete old contents or its complete new contents,
    and recovery must preserve whichever contents survived. *)

(* ====================================================================== *)
(** * Part I — What must hold for one node before and after a crash *)
(* ====================================================================== *)

(** ** 1. The concrete operations and their abstract effects *)

(** MailAPI.v: [step] defines ordinary calls. [crash_step] closes the library and clears the client heap while preserving the message map.
    [crash_step_val] proves that a crash has an outcome from every abstract state. [crash_step_non_err] rules out an error outcome. *)

(** MailRefinement.v: [compile_mail_base] pairs abstract calls with MailServer operations, and [mail_impl] registers [MailServer.Recover] as the
    concrete recovery procedure. The abstract recovery procedure in [mail_crash_refinement_seq] simply returns. *)

(** durability.rs: [observe] decodes one image. [old_or_new] checks the shape and decoded contents of the images before and after each store in
    the relevant history. The predicate below expresses the test for one candidate image. Section 2 determines which images a crash can leave. *)

(** Durability.v: Fix the state [before] and the intended state [after] using [FastSpec.step (FASTInsert addr key ptr) before result after] or
    [FastSpec.step (FASTDelete addr key) before result after]. Here [result] is what normal completion would return. A crash can interrupt the
    call before it returns anything. For a valid insert or delete that would return false, [after = before]. Later proofs apply the predicate
    below to the generated operation bodies. [FASTRecover] runs when a writer calls it under the lock. *)

Require Import FastSpec.                                                                                       (* Use the shared node image, abstract state, operation rules, and recoverable-image predicate. *)
From Demo Require Import fast_bugfree.                                                                                 (* Use the Node and Record types generated from fast_bugfree.go to describe the surviving fields and slots. *)

Definition crash_image_old_or_new (before after : FastSpec.State)                                               (* One surviving image must represent either the complete starting node contents or the complete intended ending contents. *)
    (node : fast.Node.t) (phys_records : list fast.Record.t) : Prop :=                                          (* Inputs are the two abstract states (State), surviving fields (Node.t), and surviving slots (list Record.t). The claim has type Prop. *)
  FastSpec.recoverable_node_image before node phys_records \/                                                   (* The surviving fields and slots form a recoverable image of the starting state. *)
  FastSpec.recoverable_node_image after node phys_records.                                                      (* Or those very same fields and slots form a recoverable image of the intended ending state. *)

(** ** 2. What a store can leave in persistent memory *)

(** MailTriples.v: [deliver_refinement] uses the filesystem primitive specification [wp_link_new] to add a directory entry for the prepared message. *)

(** MailRefinement.v: [exec_inv_preserve_crash] uses the filesystem crash semantics to recover facts about paths. *)

(** fast18-hwang.pdf: Section 3.3 reasons about failure atomicity at individual eight-byte writes. The writer must account for the images
    created while a key and its pointer are written separately. *)

(** storage.rs: [write_key] and [write_value] assume a durable starting image and guarantee completion of persistence on return. Under that
    contract the crash cases during the primitive are the complete images before and after the single store. *)

(** durability.rs: [event_valid] identifies the exact change made by one store. [old_or_new] checks both images of each store against the
    intended update. Here the storage contract supplies the outcomes at each cut. The Perennial proof must establish the crash assertion
    for every outcome it supplies. *)

(** perennial_sosp2019.pdf: Sections 5.1 and 6.2 connect the storage semantics to a crash invariant that the operation and recovery proofs
    maintain. The definitions below serve as the pure assertions used in that proof. *)

(** fast.go / generated/fast_bugfree.v: The writers store keys, pointers, Cnt and SearchDirFlag. The generated clflushWithMfence and mfenceIfNotTSO
    bodies perform no persistent-memory operation. The later proof must justify the storage contract for the operations it executes. *)

(** lang.v: Goose clears its ordinary heap on a crash. Reopening a node requires storage and a restart mechanism that actually supplies its
    address and records. The image below describes the node fields and records when available. *)

From Perennial.goose_lang Require Import locations.                                                             (* Use Goose locations to describe record pointer values. *)
From Perennial.Helpers Require Import Integers.                                                                 (* Use the generated code's 64-bit type for keys, Cnt and SearchDirFlag. *)

Inductive node_word_store :=                                                                                    (* Identify the single field assigned by a writer step. *)
| StoreKey (index : nat) (key : w64)                                                                            (* Set a record's key. *)
| StorePointer (index : nat) (ptr : loc)                                                                        (* Set a record's pointer, including a sentinel write. *)
| StoreCount (count : w64)                                                                                      (* Set Cnt, which may be stale in a surviving image. *)
| StoreLeftmost (ptr : loc)                                                                                     (* Install or replace the leaf marker. *)
| StoreDirection (direction : w64).                                                                             (* Set SearchDirFlag, which may also be stale after a crash. *)

Definition apply_node_word_store (before : node_image) (write : node_word_store) : option node_image :=    (* Compute the visible image after one assignment. An out-of-range record write gives None. *)
  let node := before.(image_node) in                                                                         (* Use the before-image to retain every field outside the assignment. *)
  let records := before.(image_records) in                                                                   (* Use the supplied list of slots to resolve a record index. *)
  match write with                                                                                              (* Choose the field to change. *)
  | StoreKey i key =>                                                                                           (* Write the key at slot i. *)
      option_map (fun r =>                                                                                      (* If the slot exists, update it using its old pointer. *)
        {| image_node := node; image_records := <[i := fast.Record.mk key r.(fast.Record.Ptr')]> records |})    (* Keep the header and all other slots. *)
        (nth_error records i)                                                                                   (* Find the old record at slot i. *)
  | StorePointer i ptr =>                                                                                       (* Write the pointer at slot i. *)
      option_map (fun r =>                                                                                      (* If the slot exists, update it using its old key. *)
        {| image_node := node; image_records := <[i := fast.Record.mk r.(fast.Record.Key') ptr]> records |})    (* Keep the header and all other slots. *)
        (nth_error records i)                                                                                   (* Find the old record at slot i. *)
  | StoreCount count =>                                                                                         (* Write only Cnt in the header. *)
      Some {| image_node := fast.Node.mk node.(fast.Node.LeftmostPtr') node.(fast.Node.Lock')                (* Copy the other header fields, including the current mutex value. *)
                 node.(fast.Node.SiblingPtr') node.(fast.Node.Records') count                                   (* Use the new count and the same records slice. *)
                 node.(fast.Node.NodeCapacity') node.(fast.Node.SearchDirFlag');                                (* Keep capacity and direction. *)
              image_records := records |}                                                                    (* A metadata store preserves the record list. *)
  | StoreLeftmost ptr =>
      Some {| image_node := fast.Node.mk ptr node.(fast.Node.Lock')
                 node.(fast.Node.SiblingPtr') node.(fast.Node.Records') node.(fast.Node.Cnt')
                 node.(fast.Node.NodeCapacity') node.(fast.Node.SearchDirFlag');
              image_records := records |}
  | StoreDirection direction =>                                                                                 (* Write only SearchDirFlag in the header. *)
      Some {| image_node := fast.Node.mk node.(fast.Node.LeftmostPtr') node.(fast.Node.Lock')                (* Copy the other header fields, including the current mutex value. *)
                 node.(fast.Node.SiblingPtr') node.(fast.Node.Records') node.(fast.Node.Cnt')                   (* Keep the original records slice and count. *)
                 node.(fast.Node.NodeCapacity') direction;                                                      (* Use the new direction and the existing capacity. *)
              image_records := records |}                                                                    (* A metadata store preserves the record list. *)
  end.                                                                                                          (* This describes visible field changes. The storage contract supplies the crash outcomes. *)

Definition all_crash_images_satisfy (permitted : option node_image -> Prop)                                  (* For this cut, require a possible crash outcome and show that every outcome gives a node image satisfying P. *)
    (P : fast.Node.t -> list fast.Record.t -> Prop) : Prop :=                                                   (* The caller supplies the desired property, such as section 1's old-or-new assertion. *)
  (exists outcome, permitted outcome) /\                                                                        (* A contract must supply at least one crash outcome at the cut. *)
  forall outcome, permitted outcome ->                                                                          (* Quantify over every outcome the storage semantics permits, including any with pending writes. *)
    exists image, outcome = Some image /\ P image.(image_node) image.(image_records).                     (* None represents a node that cannot be reopened and fails this requirement. *)

Definition durable_image_crash (durable : node_image) (outcome : option node_image) : Prop :=          (* A primitive that guarantees the entire image is durable permits that image at the next cut. *)
  outcome = Some durable.                                                                                       (* Use this rule at a cut only when the storage contract establishes that guarantee. *)

Definition synchronous_store_crash (before : node_image) (write : node_word_store)                           (* A synchronous word store starting with durable contents permits either endpoint while it is in progress. *)
    (outcome : option node_image) : Prop :=                                                                  (* The caller must establish the synchronous persistence contract for this primitive. *)
  match apply_node_word_store before write with                                                                 (* Find the one-word change made by this store. *)
  | Some after => outcome = Some before \/ outcome = Some after                                                 (* A crash may preserve the image before or after that change. *)
  | None => False                                                                                               (* An invalid record index gives no valid synchronous store to apply this rule to. *)
  end.                                                                                                          (* After a successful return under this contract, use durable_image_crash for the new image. *)

Lemma synchronous_store_crash_cases before write after P :                                                      (* For a valid synchronous store, checking both endpoint images is equivalent to checking every crash outcome. *)
  apply_node_word_store before write = Some after ->                                                            (* Identify the image after the specific one-word assignment. *)
  (all_crash_images_satisfy (synchronous_store_crash before write) P <->                                        (* The crash assertion quantifies over exactly the two possible images under this contract. *)
  P before.(image_node) before.(image_records) /\ P after.(image_node) after.(image_records)).      (* Check the image before the word store and the one after it. *)
Proof.                                                                                                          (* Use the two permitted endpoint cases directly. *)
  intros Hstore. unfold all_crash_images_satisfy, synchronous_store_crash. rewrite Hstore.                      (* Reduce the crash outcomes to the two endpoints of this store. *)
  split.                                                                                                        (* Prove both directions of the equivalence. *)
  - intros (_ & Hall). split.                                                                                   (* Both endpoints must satisfy the property. *)
    + destruct (Hall (Some before) (or_introl eq_refl)) as (image & Himage & HP).                               (* Choose the before-image. *)
      now injection Himage as <-.                                                                               (* Its fields are exactly those checked by P. *)
    + destruct (Hall (Some after) (or_intror eq_refl)) as (image & Himage & HP).                                (* Choose the after-image. *)
      now injection Himage as <-.                                                                               (* Its fields are exactly those checked by P. *)
  - intros (Hbefore & Hafter). split.                                                                           (* Given both facts, show that every permitted outcome satisfies P. *)
    + exists (Some before). left. reflexivity.                                                                  (* The before-image is one permitted outcome. *)
    + intros outcome [-> | ->]; eexists; split; [reflexivity | exact Hbefore | reflexivity | exact Hafter].     (* Choose the corresponding image and its proof in each case. *)
Qed.                                                                                                            (* The later crash invariant proof can use this lemma for any primitive that establishes the synchronous contract. *)

(** Durability.v: At every cut use the primitive's actual crash outcomes in [all_crash_images_satisfy]. For the synchronous contract, begin with
    [durable_image_crash], use [synchronous_store_crash] while the store runs, and use the new [durable_image_crash] once the store has
    completed persistence. A contract that allows multiple pending writes may supply additional images at a cut. Include every such image when
    proving the crash invariant. An empty helper supplies no reason to replace the existing outcomes with a fully durable image. *)

(** ** 3. The execution invariant and ownership while a writer runs *)

(** MailHeap.v: [HeapInv] relates client heap objects to their abstract values. *)

(** MailTriples.v: [InboxInv] relates a mailbox's abstract messages to its directory entries and file contents. [MailboxStatusInterp] tracks access
    during overlapping operations. [ExecInv] holds the source state, [MsgsInv], [HeapInv], and the temporary spool files [TmpInv] in a shared invariant. *)

(** MailTriples.v: [wp_lockAcquire_writer] gives Mailboat's lock holder the protected assertion and a lock token. [wp_lockRelease_writer]
    takes both back. FAST has a generated sync.Mutex field at each node. *)

(** mutex.v: [is_Mutex] is a persistent handle that writers can share. [own_Mutex] is the exclusive token for a writer that has acquired it.
    [wp_Mutex__Lock] and [wp_Mutex__Unlock] transfer the protected assertion. *)

(** fast.go / generated/fast_bugfree.v: FASTInsert and FASTDelete acquire the particular node's mutex and call FASTRecover while holding it.
    The image's Lock field belongs to the mutex proof. The writer's node assertion describes the other fields and the backing array. *)

From New.golang Require Import theory.                                                                          (* Use Go field addresses, typed points-to assertions, and backing-array ownership. *)
From New.proof.sync_proof Require Import mutex.                                                                 (* Use the existing specifications of the Go mutex operations. *)

Section WriterOwnership.                                                                                        (* Fix the Perennial heap and generated Go semantics for the live writer proof. *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}.                                                                   (* Use the existing Iris heap context and its foreign-operation semantics. *)
Context {sem : go.Semantics} {sync_sem : sync.Assumptions}.                                                     (* Use the checked Go semantics and the method definitions for sync.Mutex. *)
Collection WriterSemantics := sem + sync_sem.                                                                   (* Group the semantics needed by the generated mutex calls. *)
Local Set Default Proof Using "WriterSemantics".                                                                (* Make those semantics available to the live-writer proofs in this section. *)

#[local] Program Instance fast_record_ownership : TypedPointsto (Σ := Σ) fast.Record.t :=                       (* Interpret ownership of a record element as ownership of its two Go fields. *)
  {| typed_pointsto_def addr record dq :=                                                                       (* The permission dq applies to both the key and the pointer. *)
       ("Hkey" ∷ addr.[fast.Record.t, "Key"] ↦{dq} record.(fast.Record.Key') ∗                                  (* The key word has the value recorded in the image. *)
        "Hptr" ∷ addr.[fast.Record.t, "Ptr"] ↦{dq} record.(fast.Record.Ptr') ∗ True)%I |}.                     (* This owns the pointer field. The caller retains ownership of the byte it names. *)
Final Obligation.                                                                                               (* Show that both permissions describe the same record. *)
  intros addr dq1 dq2 [key1 ptr1] [key2 ptr2]. simpl.                                                           (* Compare the two field values separately. *)
  iIntros "[Hkey1 [Hptr1 _]] [Hkey2 [Hptr2 _]]".                                                                (* Extract the key and pointer ownership from both assertions. *)
  iCombine "Hkey1 Hkey2" gives %->.                                                                             (* Both key assertions refer to the same field. *)
  iCombine "Hptr1 Hptr2" gives %->.                                                                             (* Both pointer assertions refer to the same field. *)
  done.                                                                                                         (* Equal keys and pointers give equal records. *)
Qed.                                                                                                            (* This lets the backing-array proof interpret each element as two field assertions. *)

Definition node_ownership (addr : loc) (image : node_image) : iProp Σ :=                                        (* Own the Go node's data fields and record slots with the values in this image. *)
  let node := image.(image_node) in                                                                             (* Read the header out of the shared physical image. *)
  (addr.[fast.Node.t, "LeftmostPtr"] ↦ node.(fast.Node.LeftmostPtr') ∗                                          (* Own the stored leftmost pointer. *)
   addr.[fast.Node.t, "SiblingPtr"] ↦ node.(fast.Node.SiblingPtr') ∗                                            (* Own the stored sibling pointer. *)
   addr.[fast.Node.t, "Records"] ↦ node.(fast.Node.Records') ∗                                                  (* Own the field that contains the Records slice descriptor. *)
   addr.[fast.Node.t, "Cnt"] ↦ node.(fast.Node.Cnt') ∗                                                          (* Own the count the writer can read and change. *)
   addr.[fast.Node.t, "NodeCapacity"] ↦ node.(fast.Node.NodeCapacity') ∗                                        (* Own the stored capacity. *)
   addr.[fast.Node.t, "SearchDirFlag"] ↦ node.(fast.Node.SearchDirFlag') ∗                                      (* Own the direction counter the writer can read and change. *)
   node.(fast.Node.Records') ↦* image.(image_records))%I.                                                       (* Own the elements at the address in the slice descriptor. The lock is managed by is_Mutex. *)

Definition node_lock_inv (addr : loc) (capacity : nat) : iProp Σ :=                                             (* The mutex protects the physical image of a recoverable abstract node at this address and capacity. *)
  (∃ (state : FastSpec.State) (image : node_image),                                                             (* Choose the current abstract state and its concrete image. *)
     ⌜state.(FastSpec.node_addr) = addr ∧ state.(node_capacity) = capacity ∧                                    (* The witness describes this node with the same fixed capacity. *)
       recoverable_node_image state image.(image_node) image.(image_records)⌝ ∗                                 (* The image decodes to the current state and may still need cleanup. *)
     node_ownership addr image)%I.                                                                              (* The lock holder gets exclusive ownership of the data fields and the slice elements. *)

Definition node_exec_inv (addr : loc) (capacity : nat) : iProp Σ :=                                             (* Share the handle for this node's mutex and the invariant it protects. *)
  is_Mutex addr.[fast.Node.t, "Lock"] (node_lock_inv addr capacity).                                            (* The mutex protects the node assertion at acquisition and release. *)

Global Instance node_exec_inv_persistent addr capacity : Persistent (node_exec_inv addr capacity).              (* Threads may duplicate the handle itself. *)
Proof. unfold node_exec_inv. apply _. Qed.                                                                      (* Perennial's mutex handle is persistent. *)

Lemma init_node_exec_inv addr capacity E :                                                                      (* A zero-valued Go mutex and a recoverable node provide the shared handle. *)
  addr.[fast.Node.t, "Lock"] ↦ (zero_val sync.Mutex.t) -∗ ▷ node_lock_inv addr capacity ={E}=∗                  (* Supply the newly allocated mutex field and the resource it will protect. *)
  node_exec_inv addr capacity.                                                                                  (* The initialization proof obtains this handle once both are available. *)
Proof. unfold node_exec_inv. apply init_Mutex. Qed.                                                             (* Use Perennial's initialization rule for sync.Mutex. *)

Lemma node_writer_exclusive addr :                                                                              (* Two writers cannot both hold the token for the same node's mutex. *)
  own_Mutex addr.[fast.Node.t, "Lock"] -∗ own_Mutex addr.[fast.Node.t, "Lock"] -∗ False.                        (* The tokens refer to the same concrete lock field. *)
Proof. apply own_Mutex_exclusive. Qed.                                                                          (* Perennial proves exclusivity of its lock token. *)

Lemma wp_node_lock addr capacity :                                                                              (* Lock returns the writer token and the resources for the current node image. *)
  {{{ is_pkg_init sync ∗ node_exec_inv addr capacity }}}                                                        (* The caller has a shared node handle and the sync package is initialized. *)
    addr.[fast.Node.t, "Lock"] @! (go.PointerType sync.Mutex) @! "Lock" #()                                     (* Call Lock on the mutex field of this node. *)
  {{{ RET #(); own_Mutex addr.[fast.Node.t, "Lock"] ∗ node_lock_inv addr capacity }}}.                          (* The holder can unpack the node assertion and use its ownership in the writer proof. *)
Proof. unfold node_exec_inv. apply wp_Mutex__Lock. Qed.                                                         (* Use the acquire rule with this node's protected assertion. *)

Lemma wp_node_unlock addr capacity :                                                                            (* Unlock returns the writer token and the recoverable node resources to the mutex. *)
  {{{ is_pkg_init sync ∗ node_exec_inv addr capacity ∗                                                          (* The writer still has the shared handle. *)
      own_Mutex addr.[fast.Node.t, "Lock"] ∗ ▷ node_lock_inv addr capacity }}}                                  (* The writer returns the token and the resource for the current recoverable image. *)
    addr.[fast.Node.t, "Lock"] @! (go.PointerType sync.Mutex) @! "Unlock" #()                                   (* Call Unlock on the same mutex field. *)
  {{{ RET #(); True }}}.                                                                                        (* The shared handle remains available through persistence. *)
Proof. unfold node_exec_inv. apply wp_Mutex__Unlock. Qed.                                                       (* Use the release rule with this node's protected assertion. *)

End WriterOwnership.                                                                                            (* The live ownership rules apply to any node satisfying the single-node contract. *)

(** Durability.v: While it holds the token, a writer can reason about each intermediate image using [node_ownership]. At normal unlock it
    must provide a new [node_lock_inv]. A caller that encounters a recoverable image can run FASTRecover under the acquired lock. Section 4
    must say what survives if an active writer crashes before returning these resources. The shared handle supports competing writers.
    The concurrency proof must separately justify the lock-free reader's access to the fields and record slots that a writer can change. *)

(** ** 4. The crash invariant and the resources available after a crash *)

(** MailRefinement.v: [CrashInv] relates the source state to [MsgsInv_crash] and [TmpInv_crash]. The mailbox files and remaining spool paths still
    matter. [HeapInv_crash] is True because the client heap is cleared. [CrashStarter] gives recovery its spool resources. [CrashInner] gathers the
    resources from which [crash_inner_inv] establishes the shared crash invariant. This is the execution-to-crash connection in SOSP §5.1. *)

(** MailRefinement.v: [exec_inv_preserve_crash] obtains restart resources from the execution invariant. [crash_inv_preserve_crash] preserves
    the mailbox contents through a second crash. A writer may be interrupted before returning the resources protected by its lock. *)

(** durability.rs: The Verus proof checks [old_or_new] at each store under its storage contract. Section 2 supplies the corresponding
    set of possible images at each FAST crash cut. *)

(** fast.rs / fast18-hwang.pdf: The Verus recovery proof uses the same surviving contents as both endpoints. FAST '18 section 3 explains the
    interpretation of partially shifted records. Section 5.2 describes lazy cleanup by a writer. Cleanup preserves the decoded contents
    even when it changes the physical image. *)

(** perennial_sosp2019.pdf / crash_modality.v: The crash invariant transfers durable resources into a new execution context.
    [post_crash] uses the storage model's actual crash relation and exposes a fresh heap context. *)

From Perennial.goose_lang Require Import crash_modality.                                                        (* Use Perennial's crash modality to state what can be obtained in the restarted context. *)

Lemma durable_image_crash_satisfies image P :                                                                   (* When storage guarantees one durable image, the crash requirement reduces to checking that image. *)
  all_crash_images_satisfy (durable_image_crash image) P <-> P image.(image_node) image.(image_records).        (* The supplied predicate P must hold for the single permitted image. *)
Proof.                                                                                                          (* The guaranteed image witnesses existence and is the only allowed outcome. *)
  unfold all_crash_images_satisfy, durable_image_crash. split.                                                  (* Use the equality that defines the durable crash cut. *)
  - intros (_ & Hall). destruct (Hall (Some image) eq_refl) as (survived & Heq & HP).                           (* Obtain P for the image of the permitted outcome. *)
    now injection Heq as <-.                                                                                    (* The surviving image is the guaranteed one. *)
  - intros HP. split.                                                                                           (* Show that the guaranteed image is possible and satisfies P. *)
    + now exists (Some image).                                                                                  (* Supply the allowed outcome. *)
    + intros outcome ->. exists image. tauto.                                                                   (* Any permitted outcome names this same image. *)
Qed.                                                                                                            (* This lemma applies only after the storage contract establishes completion. *)

Section NodeCrash.                                                                                              (* State the crash obligations for arbitrary Perennial storage semantics. *)
Context `{hG : heapGS Σ}.                                                                                       (* Use the live heap context for the assertion and Perennial's crash relation. *)

Definition node_crash_inv                                                                                       (* Combine the check of every permitted image with the obligation to obtain the image that actually survives. *)
    (storage_owns : heapGS Σ -> loc -> node_image -> iProp Σ)                                                   (* The chosen storage model supplies its ownership assertion in the restarted context. *)
    (addr : loc) (permitted : option node_image -> Prop)                                                        (* State which node and which storage outcomes the proof covers at this cut. *)
    (P : fast.Node.t -> list fast.Record.t -> Prop) : iProp Σ :=                                                (* P describes the required decoded contents and shape of a surviving node. *)
  (⌜all_crash_images_satisfy permitted P⌝ ∗                                                                     (* Every permitted outcome must supply an image satisfying P. *)
   post_crash (fun restarted =>                                                                                 (* Use the actual crash transition to obtain resources in the fresh context. *)
     ∃ outcome, ⌜permitted outcome⌝ ∗                                                                           (* Identify the result of that transition as one outcome the proof checked. *)
       match outcome with                                                                                       (* Obtain storage ownership for the exact surviving image. *)
       | Some image => storage_owns restarted addr image                                                        (* The resource must refer to this node and to these surviving fields and records. *)
       | None => True                                                                                           (* The pure check above rules out an outcome in which the node cannot be reopened. *)
       end))%I.                                                                                                 (* A live writer's heap ownership and lock token alone cannot supply this assertion. *)

Lemma node_crash_inv_post storage_owns addr permitted P :                                                       (* After a crash, obtain the specific surviving image, its storage resource, and P for that image. *)
  node_crash_inv storage_owns addr permitted P -∗                                                               (* The current cut satisfies the crash invariant. *)
  post_crash (fun restarted => ∃ image,                                                                         (* The crash relation determines the surviving image in the fresh context. *)
    ⌜P image.(image_node) image.(image_records)⌝ ∗ storage_owns restarted addr image)%I.                        (* Keep the property and the storage ownership together for recovery. *)
Proof.                                                                                                          (* Combine the pure check with the post-crash resource supplied by storage. *)
  iIntros "[%Hsafe Houtcome]".                                                                                  (* Separate the check of permitted images from the crash resource. *)
  destruct Hsafe as [_ Hsafe].                                                                                  (* Use the all-outcomes part of the check. *)
  iApply (post_crash_mono with "Houtcome").                                                                     (* Reason in the restarted heap context. *)
  intros restarted. iIntros "Houtcome".                                                                         (* Obtain the outcome of the concrete crash. *)
  iDestruct "Houtcome" as (outcome) "[%Hpermitted Hstorage]".                                                   (* The storage semantics allows this very outcome. *)
  destruct (Hsafe outcome Hpermitted) as (image & -> & Himage).                                                 (* It must name a reopenable image satisfying P. *)
  iExists image. iFrame. done.                                                                                  (* Return the matching proof and storage resource. *)
Qed.                                                                                                            (* The lemma can be used even at a cut where the writer has not reached Unlock. *)

Definition node_restart_resources                                                                               (* Name what later recovery receives for one specific abstract state. *)
    (storage_owns : heapGS Σ -> loc -> node_image -> iProp Σ)                                                   (* Use the same storage ownership assertion as in node_crash_inv. *)
    (restarted : heapGS Σ) (addr : loc) (survived : FastSpec.State) : iProp Σ :=                                (* Record the abstract state that must be preserved by any later cleanup. *)
  (∃ image,                                                                                                     (* Choose the physical image that the storage resource describes. *)
     ⌜survived.(FastSpec.node_addr) = addr ∧                                                                    (* The surviving state belongs to this node. *)
       recoverable_node_image survived image.(image_node) image.(image_records)⌝ ∗                              (* This image decodes to those contents and can still need cleanup. *)
     storage_owns restarted addr image)%I.                                                                      (* Recovery keeps access to the backing storage for that same image. *)

Lemma node_update_crash_restart storage_owns addr permitted before after :                                      (* An interrupted update yields restart resources for the old or the new abstract state. *)
  before.(FastSpec.node_addr) = addr -> after.(FastSpec.node_addr) = addr ->                                    (* The two endpoints of the update must refer to this one node. *)
  node_crash_inv storage_owns addr permitted (crash_image_old_or_new before after) -∗                           (* At this cut every allowed crash image is recoverable as one of the endpoints. *)
  post_crash (fun restarted => ∃ survived : FastSpec.State,                                                     (* Choose the abstract contents represented by the actual surviving image. *)
    ⌜survived = before ∨ survived = after⌝ ∗ node_restart_resources storage_owns restarted addr survived)%I.    (* Carry one particular state into later cleanup along with its storage resource. *)
Proof.                                                                                                          (* Apply the general crash-invariant rule and use the old-or-new fact for the actual image. *)
  intros Hbefore_addr Hafter_addr. iIntros "Hinv".                                                              (* Both abstract states refer to the same address. *)
  iPoseProof (node_crash_inv_post with "Hinv") as "Hcrashed".                                                   (* Obtain the protected surviving image in the restarted context. *)
  iApply (post_crash_mono with "Hcrashed").                                                                     (* Turn that image into the restart assertion. *)
  intros restarted. iIntros "Himage".                                                                           (* Work with the image and its storage ownership after the crash. *)
  iDestruct "Himage" as (image) "[%Hcontents Hstorage]".                                                        (* The image has already passed the old-or-new test. *)
  destruct Hcontents as [Hbefore | Hafter].                                                                     (* Select the state represented by this physical image. *)
  - iExists before. iSplit; first by iPureIntro; left.                                                          (* The surviving contents are the old contents. *)
    iExists image. iFrame. done.                                                                                (* Keep the storage resource for the chosen image. *)
  - iExists after. iSplit; first by iPureIntro; right.                                                          (* The surviving contents are the new contents. *)
    iExists image. iFrame. done.                                                                                (* Keep the storage resource for the chosen image. *)
Qed.                                                                                                            (* The later cleanup proof uses the selected state as its fixed argument. *)

Lemma node_fixed_contents_crash_restart storage_owns addr permitted expected :                                  (* If every crash preserves one specified state, restart receives resources for exactly that state. *)
  expected.(FastSpec.node_addr) = addr ->                                                                       (* The expected contents belong to this node. *)
  node_crash_inv storage_owns addr permitted (recoverable_node_image expected) -∗                               (* Use the new state after success or the selected surviving state during cleanup. *)
  post_crash (fun restarted => node_restart_resources storage_owns restarted addr expected).                    (* Return resources for those contents even if the physical representation has changed. *)
Proof.                                                                                                          (* Extract the qualifying image without choosing between two abstract states. *)
  intros Haddr. iIntros "Hinv".                                                                                 (* The expected state has the correct address. *)
  iPoseProof (node_crash_inv_post with "Hinv") as "Hcrashed".                                                   (* Get a surviving image of the specified state. *)
  iApply (post_crash_mono with "Hcrashed").                                                                     (* Package that image for restart. *)
  intros restarted. iIntros "Himage".                                                                           (* Work in the fresh context. *)
  iDestruct "Himage" as (image) "[%Hcontents Hstorage]".                                                        (* Keep the physical representation and its storage ownership. *)
  iExists image. iFrame. done.                                                                                  (* The abstract state stays fixed. *)
Qed.                                                                                                            (* A second crash during cleanup cannot switch back to the other update endpoint. *)

End NodeCrash.                                                                                                  (* The crash obligations above apply to any storage model supplying the stated resources. *)

Section ReopenedNode.                                                                                           (* Once storage has reopened the node, recover the live writer interface. *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}.                                                                   (* Here hG is the live context of the restarted execution. *)
Context {sem : go.Semantics} {sync_sem : sync.Assumptions}.                                                     (* Use the Go semantics and the sync package's mutex model. *)
Collection ReopenSemantics := sem + sync_sem.                                                                   (* Group the semantics needed to rebuild the writer handle. *)
Local Set Default Proof Using "ReopenSemantics".                                                                (* Keep this proof setting local to the restart lemma. *)

Lemma reopen_node_exec_inv addr survived image E :                                                              (* Build the shared writer handle from a reopened node and its newly initialized mutex. *)
  survived.(FastSpec.node_addr) = addr ->                                                                       (* The reopened address is the one described by the surviving abstract state. *)
  recoverable_node_image survived image.(image_node) image.(image_records) ->                                   (* The concrete representation may still need lazy cleanup. *)
  addr.[fast.Node.t, "Lock"] ↦ (zero_val sync.Mutex.t) -∗ node_ownership addr image ={E}=∗                      (* The storage reopening proof must provide these resources in the new heap. *)
  node_exec_inv addr survived.(node_capacity).                                                                  (* The next writer can acquire the fresh mutex and work with this node. *)
Proof.                                                                                                          (* Reestablish Section 3's lock invariant using the supplied image. *)
  intros Haddr Himage. iIntros "Hmutex Hnode".                                                                  (* Use the restarted heap resources. *)
  iApply (init_node_exec_inv with "Hmutex [Hnode]").                                                            (* Install the invariant in the new mutex. *)
  iNext. iExists survived, image. iFrame. done.                                                                 (* Put the recoverable image and its ownership under the lock. *)
Qed.                                                                                                            (* This packages a node after reopening. The storage implementation must justify the reopening itself. *)

End ReopenedNode.                                                                                               (* Later operation proofs may use the normal and crash assertions together. *)

(** Durability.v: For every cut of an update, establish [node_crash_inv] from the storage contract with [crash_image_old_or_new].
    After successful return use [recoverable_node_image] for the new state at every cut until the next update. During cleanup use it for
    the particular state that survived. No pre-crash mutex token is passed to restart. The concrete proof must connect the actual crash
    relation to storage ownership of the actual surviving image and justify reopening before using [reopen_node_exec_inv]. *)

(** ** 5. Establishing the initial node *)

(** MailAPI.v: [initP] specifies the abstract starting state with a closed library, an empty client heap, and empty, unlocked mailboxes. *)

(** MailRefinement.v: [init_absr] pairs [Mail.initP] with concrete filesystem conditions in [init_base]. [init_dirs], [init_base_dirs_empty], [init_wf],
    and [init_exec_inner] establish the starting facts. [exec_inner_inv] packages the initial resources into [ExecInv]. *)

(** perennial_sosp2019.pdf / MailRefinement.v: Pair the abstract initial state with the resources that make it runnable.
    [init_exec_inner] establishes those resources for Mailboat, whose files are already in its persistent filesystem model. *)

(** fast18-hwang.pdf: Section 3 interprets the record sequence using its trailing nil sentinel. With zero records in use, that sentinel
    is the first slot and decoding gives the empty sequence. *)

(** storage.rs: Verus [format_region] initializes an explicit persistent region and writes the valid header only after the records are
    durable. FAST's generated NewNode allocates its header and slice through the ordinary Goose heap. *)

Local Lemma initial_node_image_is_clean addr capacity leftmost sl :                                                      (* The zeroed records and initial fields represent a clean, empty node. *)
  addr ≠ null -> (0 < sint.Z capacity < 2^63 - 1)%Z ->                                                          (* Use the fresh address and the accepted signed-capacity range. *)
  exists state, initP addr capacity state /\                                                                    (* The witness is the abstract initial state at this address. *)
    clean_node_image state (fast.Node.mk leftmost (zero_val sync.Mutex.t) null sl (W64 0) capacity (W64 0))         (* NewNode sets the leftmost marker, Records, and capacity. *)
      (replicate (S (Z.to_nat (sint.Z capacity))) (zero_val fast.Record.t)).                                    (* The first zeroed slot is the sentinel. *)
Proof.                                                                                                          (* Construct the empty abstract state and check the decoder. *)
  intros Haddr Hcapacity.                                                                                       (* Keep the allocation address and valid capacity. *)
  set (n := Z.to_nat (sint.Z capacity)).                                                                        (* Read the Go capacity as a number of usable slots. *)
  assert (Hn : Z.of_nat n = sint.Z capacity) by (unfold n; rewrite Z2Nat.id; lia).                              (* Relate the slot count to the signed word. *)
  set (state := {| FastSpec.node_addr := addr; node_capacity := n; node_valid_pairs := [] |}).                  (* The abstract node contains no valid pairs. *)
  assert (Hinit : initP addr capacity state).                                                                   (* Check the initial-state predicate. *)
  { unfold initP, state_wf, state. cbn.                                                                         (* Reduce the fields of the empty record sequence. *)
    repeat split; try assumption; try reflexivity; try constructor; try lia. }                                  (* The address and capacity satisfy the bounds and the empty sequence is ordered. *)
  exists state. split; first exact Hinit.                                                                       (* Use the same state for the concrete initial image. *)
  unfold clean_node_image, recoverable_node_image. cbn [replicate].                                             (* Expose the first zeroed record and the remaining slots. *)
  split.                                                                                                        (* Check recoverability before checking the count and sentinel position. *)
  - split; first exact (proj1 Hinit).                                                                           (* Reuse abstract well-formedness. *)
    split; first reflexivity.                                                                                   (* The sibling pointer is nil. *)
    split; first (symmetry; exact Hn).                                                                          (* The node capacity matches the abstract capacity. *)
    split; first by cbn [length]; rewrite length_replicate.                                                     (* There is one slot for the sentinel in addition to the usable slots. *)
    split; first reflexivity.                                                                                   (* The first nil pointer ends decoding immediately. *)
    exists [], (zero_val fast.Record.t), (replicate n (zero_val fast.Record.t)).                                (* There are no records before the sentinel. *)
    repeat (split; first reflexivity). split; first tauto.                                                      (* The leading sentinel has a nil pointer and no predecessor records. *)
    left. constructor; [apply not_elem_of_nil | constructor].                                                   (* The prefix contains only the leftmost pointer. *)
  - split; first reflexivity.                                                                                   (* Cnt is zero, the number of valid pairs. *)
    exists (zero_val fast.Record.t). split; reflexivity.                                                        (* The slot at index zero is the nil sentinel. *)
Qed.                                                                                                            (* The constructor proof uses this pure fact about its allocated values. *)

Section NewNodeProof.                                                                                           (* Prove the constructor under the standard generated Goose semantics. *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}.                                                                   (* Use Perennial's live heap context. *)
Context {sem : go.Semantics} {fast_sem : fast.Assumptions}.                                                     (* Use the layout and operations of the generated FAST package. *)
Collection NewNodeSemantics := sem + fast_sem.                                                                  (* Include the semantics of the imported sync and math packages. *)
Local Set Default Proof Using "NewNodeSemantics".                                                               (* Keep these proof dependencies local. *)

#[local] Existing Instance fast_record_ownership.                                                               (* Reuse the record ownership from section 3 for the allocated slice. *)
#[local] Instance fast_record_allocation : IntoValTypedUnderlying fast.Record.t fast.Recordⁱᵐᵖˡ.                (* Use the generated Record layout for slice allocation. *)
Proof. solve_into_val_typed_struct. Qed.                                                                        (* Use Perennial's struct allocation and field rules. *)

#[local] Program Instance fast_node_allocation_ownership : TypedPointsto (Σ := Σ) fast.Node.t :=                (* Split the newly allocated Node into individual field resources. *)
  {| typed_pointsto_def addr node dq :=                                                                         (* Each field initially has permission dq. *)
       ("Hleft" ∷ addr.[fast.Node.t, "LeftmostPtr"] ↦{dq} node.(fast.Node.LeftmostPtr') ∗                       (* Own the leftmost pointer. *)
        "Hlock" ∷ addr.[fast.Node.t, "Lock"] ↦{dq} node.(fast.Node.Lock') ∗                                     (* Own the zero mutex until the lock invariant is installed. *)
        "Hsibling" ∷ addr.[fast.Node.t, "SiblingPtr"] ↦{dq} node.(fast.Node.SiblingPtr') ∗                      (* Own the sibling pointer. *)
        "Hrecords" ∷ addr.[fast.Node.t, "Records"] ↦{dq} node.(fast.Node.Records') ∗                            (* Own the descriptor of the allocated slice. *)
        "Hcount" ∷ addr.[fast.Node.t, "Cnt"] ↦{dq} node.(fast.Node.Cnt') ∗                                      (* Own the initial count. *)
        "Hcapacity" ∷ addr.[fast.Node.t, "NodeCapacity"] ↦{dq} node.(fast.Node.NodeCapacity') ∗                 (* Own the requested capacity. *)
        "Hdirection" ∷ addr.[fast.Node.t, "SearchDirFlag"] ↦{dq} node.(fast.Node.SearchDirFlag') ∗              (* Own the direction counter. *)
        True)%I |}.                                                                                             (* All resources describe the fields of one allocation. *)
Final Obligation. solve_typed_pointsto_agree. Qed.                                                              (* Perennial checks that overlapping permissions agree on every field. *)

#[local] Instance fast_node_allocation : IntoValTypedUnderlying fast.Node.t fast.Nodeⁱᵐᵖˡ.                      (* Use the generated Node layout for the header allocation. *)
Proof. solve_into_val_typed_struct. Qed.                                                                        (* Use the same struct proof rules as for Record. *)

Lemma wp_NewNode capacity :                                                                                     (* The generated constructor returns a fresh empty node with a usable writer mutex. *)
  {{{ ⌜(0 < sint.Z capacity < 2^63 - 1)%Z⌝ }}}                                                                  (* The input is in the range accepted by NewNode. *)
    fast.NewNodeⁱᵐᵖˡ #capacity                                                                                  (* Run the generated body, including its check and both allocations. *)
  {{{ addr state image, RET #addr;                                                                              (* Return the address and existential witnesses for the initial state and physical image. *)
      ⌜initP addr capacity state ∧ clean_node_image state image.(image_node) image.(image_records)⌝ ∗           (* The live state starts empty and the allocated records have a clean representation. *)
      node_exec_inv addr state.(node_capacity) }}}.                                                             (* The caller gets the shared node handle, with the writable resources under its mutex. *)
Proof.                                                                                                          (* Follow the constructor, then install the invariant. *)
  iIntros (Φ) "%Hcapacity HΦ".                                                                                  (* Enter the proof with the signed-capacity bound. *)
  rewrite /fast.NewNodeⁱᵐᵖˡ. wp_call.                                                                           (* Enter the actual generated function body. *)
  wp_alloc cap_addr as "Hcap". wp_auto.                                                                         (* Allocate and read the local parameter. *)
  rewrite bool_decide_false; last word.                                                                         (* The positive capacity rules out the first panic condition. *)
  rewrite /math.MaxInt64. wp_auto.                                                                              (* Evaluate the upper bound in the generated check. *)
  rewrite bool_decide_false; last word.                                                                         (* The upper bound also rules out the second panic condition. *)
  wp_auto.
  wp_alloc leftmost as "Hmarker". wp_auto.                                                                      (* Allocate the leftmost marker before the records slice. *)
  (* Perennial array.v: into_val_typed_array admits its wp_alloc_def case in this checkout. That case says GoAlloc of an
     array with initial value v returns an address l with ownership l ↦ v. wp_slice_make2 relies on this rule for Records' backing array. *)
  wp_apply (wp_slice_make2 (V := fast.Record.t)) as (records_slice) "[Hslots _]"; first word.                   (* Allocate one zeroed record per slot, including the sentinel slot. *)
  rewrite -wp_fupd.                                                                                             (* Allow allocation of the Iris mutex invariant in the postcondition. *)
  wp_alloc addr as "Hnode". wp_auto.                                                                            (* Allocate the generated Node value and finish the return. *)
  iDestruct (typed_pointsto_not_null with "Hnode") as %Haddr.                                                   (* The allocator returned a non-nil address. *)
  iStructNamed "Hnode".                                                                                         (* Expose the allocated fields, including the zero-valued mutex. *)
  assert (Hlen : sint.nat (word.add capacity (W64 1)) = S (Z.to_nat (sint.Z capacity))) by word.                (* The checked addition gives the usable slots plus one sentinel. *)
  iEval (rewrite Hlen) in "Hslots".                                                                             (* Express the allocated slice in terms of the abstract capacity. *)
  destruct (initial_node_image_is_clean addr capacity leftmost records_slice Haddr Hcapacity) as (state & Hinit & Hclean).    (* Use the initial-image lemma for this concrete allocation. *)
  set (image := {| image_node := fast.Node.mk leftmost (zero_val sync.Mutex.t) null records_slice (W64 0) capacity (W64 0);    (* Name the node image supplied to the postcondition. *)
    image_records := replicate (S (Z.to_nat (sint.Z capacity))) (zero_val fast.Record.t) |}).                   (* Use all the slots from the allocated backing array. *)
  iMod (init_node_exec_inv addr state.(node_capacity) with "Hlock [Hleft Hsibling Hrecords Hcount Hcapacity Hdirection Hslots]") as "#Hready".    (* Install section 3's invariant in the actual mutex field. *)
  { iNext. iExists state, image. iSplit.                                                                        (* Supply the recoverable starting image and the resources the mutex protects. *)
    { iPureIntro. exact (conj (proj1 (proj2 Hinit)) (conj eq_refl (proj1 Hclean))). }                           (* The clean image is recoverable at the same address and capacity. *)
    unfold node_ownership, image. cbn. iFrame. }                                                                (* Transfer the allocated data fields and slice ownership into the mutex invariant. *)
  iApply ("HΦ" $! addr state image). iFrame "Hready". done.                                                     (* Return the initialized abstract state, clean image, and shared writer handle. *)
Qed.                                                                                                            (* The generated NewNode establishes the live initial invariant. *)

End NewNodeProof.                                                                                               (* Close the proof of the generated constructor. *)

Section InitialCrash.                                                                                           (* Describe restart for an empty node that has already been published to durable storage. *)
Context `{hG : heapGS Σ}.                                                                                       (* Use the actual Perennial storage interpretation. *)

Lemma initial_node_crash_restart storage_owns addr capacity permitted state :                                   (* An initialized node whose storage satisfies the crash invariant can be reopened with the same empty state. *)
  initP addr capacity state ->                                                                                  (* Use the abstract starting state established by NewNode. *)
  node_crash_inv storage_owns addr permitted (recoverable_node_image state) -∗                                  (* The allocator or publisher of durable storage must establish this invariant. *)
  post_crash (fun restarted => node_restart_resources storage_owns restarted addr state).                       (* Restart gets the storage resource for the same initial contents. *)
Proof.                                                                                                          (* Use section 4 with the initial state fixed. *)
  intros (_ & Haddr & _).                                                                                       (* The abstract initial state names the returned node address. *)
  now apply node_fixed_contents_crash_restart.                                                                  (* The supplied storage assertion carries that state across the crash. *)
Qed.                                                                                                            (* This is conditional on the durable storage invariant at the initial cut. *)

End InitialCrash.                                                                                               (* The live constructor proof and durable publication are separate obligations. *)

(* ====================================================================== *)
(** * Part II — Proving which contents survive the Go operations *)
(* ====================================================================== *)

(** ** 6. Atomic steps and crashes during ordinary execution *)

(** MailAPILemmas.v: [deliver_start_step_inv_do] advances the abstract delivery call. [delete_step_inv] extracts the facts available for a pending delete. *)

(** MailTriples.v: [wp_writeBuf], [wp_createTmp], and the temporary-path lemmas account for intermediate concrete work. The operation proofs maintain [ExecInv]. *)

(** MailRefinement.v: [exec_inv_preserve_crash] turns the resources protected by [ExecInv] into the resources needed after a crash. *)

(** fast18-hwang.pdf: Section 3 treats key and pointer stores separately. Its decoder rules determine whether a particular intermediate
    image is allowed. Section 6 proves the effect of one store. The insert, delete, and cleanup proofs must establish those decoder facts. *)

(** durability.rs: Verus [event_valid] identifies the one field written and relates the before and after images. Its [old_or_new] check
    examines the images allowed by the storage contract. *)

(** perennial_sosp2019.pdf / MailTriples.v: Use the live heap proof rules for the assignment and account for crashes through a separate
    assertion, as in Mailboat's intermediate operation proofs and crash invariant. *)

From Perennial.program_logic Require Import crash_weakestpre.                                                   (* Use WPC to carry a crash assertion beside the normal store postcondition. *)

Section NodeWordStores.                                                                                         (* Prove the effect of one generated Go assignment under the writer's ownership. *)
Context `{hG : heapGS Σ, !ffi_semantics _ _}.                                                                   (* Use the Perennial heap and storage semantics. *)
Context {sem : go.Semantics} {fast_sem : fast.Assumptions}.                                                     (* Use the generated node and record field layouts. *)
Collection NodeStoreSemantics := sem + fast_sem.                                                                (* Group the semantics used by the stores and helper calls. *)
Local Set Default Proof Using "NodeStoreSemantics".                                                             (* Keep the dependencies local to these proofs. *)

#[local] Existing Instance fast_record_ownership.                                                               (* Use the field-level record ownership of section 3. *)

Definition node_word_store_expr (addr : loc) (write : node_word_store) : lang.goose_lang.expr :=                (* Describe the generated store expression once the target address, index and new value are known. *)
  match write with                                                                                              (* Select the one field this store changes. *)
  | StoreKey index key =>                                                                                       (* Use the Records slice to find the key field of slot index. *)
      ((StructFieldRef fast.Record "Key"                                                                        (* Resolve the field address in the generated Record layout. *)
        (IndexRef (go.SliceType fast.Record)                                                                    (* Bounds-check the slot using the slice. *)
          (![go.SliceType fast.Record] (StructFieldRef fast.Node "Records" #addr), #(W64 (Z.of_nat index)))))    (* Load the descriptor and supply the known index at Go's word type. *)
        <-[go.uint64] #key)%E                                                                                   (* Assign the new unsigned key. *)
  | StorePointer index ptr =>                                                                                   (* Use the Records slice to find the pointer field of slot index. *)
      ((StructFieldRef fast.Record "Ptr"                                                                        (* Resolve the field address in the generated Record layout. *)
        (IndexRef (go.SliceType fast.Record)                                                                    (* Bounds-check the slot using the slice. *)
          (![go.SliceType fast.Record] (StructFieldRef fast.Node "Records" #addr), #(W64 (Z.of_nat index)))))    (* Use the same slice access as a key store. *)
        <-[go.PointerType go.byte] #ptr)%E                                                                      (* Assign a pointer value, including a nil sentinel pointer. *)
  | StoreCount count =>                                                                                         (* The count is a field of the node header. *)
      ((StructFieldRef fast.Node "Cnt" #addr) <-[go.int64] #count)%E                                            (* Assign the signed count word. *)
  | StoreLeftmost ptr =>
      ((StructFieldRef fast.Node "LeftmostPtr" #addr) <-[go.PointerType go.byte] #ptr)%E
  | StoreDirection direction =>                                                                                 (* The direction counter is also a field of the header. *)
      ((StructFieldRef fast.Node "SearchDirFlag" #addr) <-[go.uint64] #direction)%E                             (* Assign the unsigned direction word. *)
  end.                                                                                                          (* These expressions change the live heap. *)

Local Lemma node_record_nth_error (records : list fast.Record.t) index :                                        (* The pure image update and Iris slice rules select the same record. *)
  nth_error records index = records !! index.                                                                   (* Relate the two list lookup notations. *)
Proof.                                                                                                          (* Compare the definitions on each index and each list. *)
  revert records. induction index; intros [|r records]; cbn; auto.                                              (* Both lookups stop at the same point. *)
Qed.                                                                                                            (* Use the equality when passing a valid record index to the slice rule. *)

Local Lemma node_record_index_bounds (records : list fast.Record.t) sl index record :                           (* A record present in the owned slice has an in-bounds Go index. *)
  nth_error records index = Some record ->                                                                      (* The pure image contains a record at this index. *)
  sl ↦* records -∗                                                                                              (* The descriptor and its backing array agree on the list of records. *)
  ⌜(0 ≤ Z.of_nat index < sint.Z sl.(slice.len))%Z ∧                                                             (* The index fits within the actual slice. *)
    sint.Z (W64 (Z.of_nat index)) = Z.of_nat index⌝.                                                            (* Its Go word represents the same nonnegative integer. *)
Proof.                                                                                                          (* Combine the slice length and lookup facts. *)
  intros Hlookup. iIntros "Hslots".                                                                             (* Use the actual backing slice. *)
  iDestruct (own_slice_len with "Hslots") as %(Hlen & Hnonneg).                                                 (* Relate the list length to the signed slice length. *)
  iPureIntro.                                                                                                   (* The index facts are pure. *)
  assert (Hindex : (index < length records)%nat) by (apply nth_error_Some; congruence).                         (* A successful lookup witnesses an in-bounds index. *)
  assert (HlenZ : Z.of_nat (length records) = sint.Z sl.(slice.len)) by (rewrite Hlen Z2Nat.id; lia).           (* Use the signed integer length to compare the values. *)
  split; first lia. word.                                                                                       (* An index below a nonnegative signed length is representable without overflow. *)
Qed.                                                                                                            (* The generated index check uses these bounds. *)

Lemma wp_node_word_store addr before write after :                                                              (* The actual Go assignment updates the owned image exactly as specified by apply_node_word_store. *)
  apply_node_word_store before write = Some after ->                                                            (* The pure update identifies a valid field and its resulting image. *)
  {{{ node_ownership addr before }}}                                                                            (* Supply the fields and record slots owned by the writer. *)
    node_word_store_expr addr write                                                                             (* Execute the corresponding generated assignment with its evaluated arguments. *)
  {{{ RET #(); node_ownership addr after }}}.                                                                   (* Return ownership of the updated live image. *)
Proof.                                                                                                          (* Apply the appropriate typed store rule and rebuild the ownership assertion. *)
  destruct before as [node records]. intros Hstore. iIntros (Φ) "Hown HΦ".                                      (* Unpack the starting image. *)
  iEval (unfold node_ownership; cbn) in "Hown".                                                                 (* Expose the node fields and backing array. *)
  iDestruct "Hown" as "(Hleft & Hsibling & Hrecords & Hcount & Hcapacity & Hdirection & Hslots)".               (* Keep each field's resource available. *)
  destruct write as [index key|index ptr|count|ptr|direction]; cbn [apply_node_word_store node_word_store_expr image_node image_records] in Hstore |- *.    (* Match the generated expression to its corresponding pure update. *)
  - destruct (nth_error records index) as [record|] eqn:Hlookup; last discriminate.                             (* Select the record whose key changes. *)
    injection Hstore as <-.                                                                                     (* Identify the complete image after the store. *)
    iDestruct (node_record_index_bounds with "Hslots") as %(Hbounds & Hsigned); first exact Hlookup.            (* Justify the actual bounds check. *)
    wp_auto.                                                                                                    (* Load the Records slice descriptor and expose the index check. *)
    rewrite Hsigned decide_True; last exact Hbounds. wp_pures.                                                  (* Resolve the slot address and its Key field. *)
    iDestruct (own_slice_elem_acc (Z.of_nat index) record with "Hslots") as "[Hrecord Hclose]"; first lia.      (* Take the selected record out of the slice ownership. *)
    { rewrite Nat2Z.id. rewrite <- node_record_nth_error. exact Hlookup. }                                      (* The same record was used by apply_node_word_store. *)
    iDestruct (typed_pointsto_not_null with "Hrecord") as %Hnonnull.                                            (* The selected record has a concrete address. *)
    iStructNamed "Hrecord".                                                                                     (* Expose its Key and Ptr fields. *)
    wp_store.                                                                                                   (* Write only Key. *)
    iSpecialize ("Hclose" $! (fast.Record.mk key record.(fast.Record.Ptr')) with "[Hkey Hptr]").                (* Put the updated record back in the slice. *)
    { iApply typed_pointsto_combine; first done. simpl. iFrame. }                                               (* Combine the new key and the unchanged pointer. *)
    iEval (rewrite Nat2Z.id) in "Hclose".                                                                       (* Use the original natural-number index in the updated list. *)
    wp_pures. iApply "HΦ". unfold node_ownership. cbn. iFrame.                                                  (* Frame the unchanged header and return the updated slice. *)
  - destruct (nth_error records index) as [record|] eqn:Hlookup; last discriminate.                             (* Select the record whose pointer changes. *)
    injection Hstore as <-.                                                                                     (* Identify the complete image after the store. *)
    iDestruct (node_record_index_bounds with "Hslots") as %(Hbounds & Hsigned); first exact Hlookup.            (* Justify the actual bounds check. *)
    wp_auto.                                                                                                    (* Load the Records slice descriptor and expose the index check. *)
    rewrite Hsigned decide_True; last exact Hbounds. wp_pures.                                                  (* Resolve the slot address and its Ptr field. *)
    iDestruct (own_slice_elem_acc (Z.of_nat index) record with "Hslots") as "[Hrecord Hclose]"; first lia.      (* Open ownership of the one record. *)
    { rewrite Nat2Z.id. rewrite <- node_record_nth_error. exact Hlookup. }                                      (* Use the selected record from the image. *)
    iDestruct (typed_pointsto_not_null with "Hrecord") as %Hnonnull.                                            (* The selected record has a concrete address. *)
    iStructNamed "Hrecord".                                                                                     (* Expose Key and Ptr separately. *)
    wp_store.                                                                                                   (* Write only Ptr. *)
    iSpecialize ("Hclose" $! (fast.Record.mk record.(fast.Record.Key') ptr) with "[Hkey Hptr]").                (* Put the updated record back in the slice. *)
    { iApply typed_pointsto_combine; first done. simpl. iFrame. }                                               (* Combine the unchanged key and the new pointer. *)
    iEval (rewrite Nat2Z.id) in "Hclose".                                                                       (* Use the original index in the updated list. *)
    wp_pures. iApply "HΦ". unfold node_ownership. cbn. iFrame.                                                  (* Return the header and the updated slice. *)
  - injection Hstore as <-. wp_auto.                                                                            (* Only the Cnt field changes. *)
    wp_pures. iApply "HΦ". unfold node_ownership. cbn. iFrame.                                                  (* Return all the fields with the new count. *)
  - injection Hstore as <-. wp_auto.                                                                            (* Only LeftmostPtr changes. *)
    wp_pures. iApply "HΦ". unfold node_ownership. cbn. iFrame.
  - injection Hstore as <-. wp_auto.                                                                            (* Only the SearchDirFlag field changes. *)
    wp_pures. iApply "HΦ". unfold node_ownership. cbn. iFrame.                                                  (* Return all the fields with the new direction counter. *)
Qed.                                                                                                            (* The record and metadata rules describe one store's effect on the live node. *)

Lemma wpc_node_word_store addr before write after storage_owns permitted P :                                    (* Use the live store proof while carrying the crash invariant required at this cut. *)
  apply_node_word_store before write = Some after ->                                                            (* The write gives the stated live image. *)
  node_ownership addr before -∗                                                                                 (* The writer owns the node while the assignment runs. *)
  node_crash_inv storage_owns addr permitted P -∗                                                               (* The storage proof must already supply the outcomes and resources needed if this assignment is interrupted. *)
  WPC (node_word_store_expr addr write) @ ⊤                                                                     (* Execute the same Go assignment with a normal and a crash postcondition. *)
  {{ v, ⌜v = (#())%V⌝ ∗ node_ownership addr after ∗ node_crash_inv storage_owns addr permitted P }}             (* On normal return keep the updated live image and the supplied storage assertion. *)
  {{ node_crash_inv storage_owns addr permitted P }}.                                                           (* If it crashes, section 4 extracts the surviving image and the property P. *)
Proof.                                                                                                          (* Frame the crash assertion through the ordinary heap proof. *)
  intros Hstore. iIntros "Hnode Hcrash".                                                                        (* Separate live ownership from the storage assertion. *)
  iApply wp_wpc_frame. iFrame "Hcrash".                                                                         (* Use Perennial's rule for carrying the same crash obligation through a live operation. *)
  wp_apply (wp_node_word_store with "Hnode"); first exact Hstore.                                               (* Use the verified one-word change. *)
  iIntros "Hnode Hcrash". iFrame. iPureIntro. reflexivity.                                                      (* Return the updated node and the supplied assertion. *)
Qed.                                                                                                            (* A proof that changes the allowed storage outcomes must establish that change at the storage boundary. *)

Lemma wp_fast_mfenceIfNotTSO :                                                                                  (* The generated fence helper returns without calling a storage primitive. *)
  {{{ True }}} fast.mfenceIfNotTSOⁱᵐᵖˡ #() {{{ RET #(); True }}}.                                               (* The body has no live node resource to update. *)
Proof.                                                                                                          (* Run the generated body. *)
  iIntros (Φ) "_ HΦ". rewrite /fast.mfenceIfNotTSOⁱᵐᵖˡ. wp_call.                                                (* The helper returns unit. *)
  by iApply "HΦ".                                                                                               (* The normal result supplies no persistence fact. *)
Qed.                                                                                                            (* An explicit storage rule is still needed for a real persistence operation. *)

Lemma wp_fast_clflushWithMfence (record_addr : loc) :                                                           (* The generated flush helper returns without persisting the argument record. *)
  {{{ True }}} fast.clflushWithMfenceⁱᵐᵖˡ #record_addr {{{ RET #(); True }}}.                                   (* The helper receives a pointer value. *)
Proof.                                                                                                          (* Run the generated body and its local argument allocation. *)
  iIntros (Φ) "_ HΦ". rewrite /fast.clflushWithMfenceⁱᵐᵖˡ. wp_call. wp_auto.                                    (* It allocates the local argument and returns. *)
  by iApply "HΦ".                                                                                               (* No durability postcondition is supplied. *)
Qed.                                                                                                            (* The caller can frame its prior crash assertion through this helper. *)

End NodeWordStores.                                                                                             (* Later proofs can use these rules while the writer holds its mutex. *)

(** Durability.v: Under a storage contract that permits the two synchronous endpoints, [synchronous_store_crash_cases] reduces the pure
    part of [node_crash_inv] to checking both images. Other contracts can supply other allowed outcomes. [wpc_node_word_store] carries the
    supplied crash assertion through a live assignment. To strengthen it at a particular step, a later proof must use the actual storage
    transition. Sections 7--9 also have to show how each image decodes at their cuts, including the cut before the first store and the
    cuts during writer-invoked cleanup and before return. *)

(** *** Whole writer calls *)

(** MailTriples.v: [deliver_refinement] and [delete_refinement] surround the full operation calls with preconditions and postconditions.
    Here a crash can leave the image at any cut in a call's sequence of node word stores. Steps between stores retain the same node image. *)

Fixpoint node_store_snapshots (image : node_image) (writes : list node_word_store) : option (list node_image) :=   (* Replay the stores and record the initial image and the image after each store. *)
  match writes with
  | [] => Some [image]                                                                                           (* The final image is itself a cut, even for a call with no stores. *)
  | write :: rest =>
      match apply_node_word_store image write with
      | Some next => option_map (cons image) (node_store_snapshots next rest)                                    (* Keep the image before this store and continue from its exact result. *)
      | None => None                                                                                            (* An invalid store cannot produce a sequence of images. *)
      end
  end.

Lemma marker_replacement_preserves_pairs old_marker new_marker records :
  (forall first rest, records = first :: rest ->
    first.(fast.Record.Ptr') ≠ null ->
    old_marker ≠ first.(fast.Record.Ptr') /\ new_marker ≠ first.(fast.Record.Ptr')) ->
  valid_pairs new_marker records = valid_pairs old_marker records.
Proof.
  intros Hfresh. destruct records as [|first rest]; first reflexivity.
  cbn [valid_pairs]. case_decide as Hnil; first reflexivity.
  destruct (Hfresh first rest eq_refl Hnil) as [Hold Hnew].
  rewrite !decide_False; congruence.
Qed.

Definition snapshot_crash (snapshots : list node_image) (outcome : option node_image) : Prop :=                  (* A crash can select any image in this sequence. *)
  exists image, outcome = Some image /\ In image snapshots.                                                    (* Include the entry image and all completed word stores. *)

Local Lemma empty_snapshot_rejects_update before after snapshots image :                                        (* A cut decoding to the empty node violates old-or-new when both endpoints have pairs. *)
  In image snapshots ->
  valid_pairs image.(image_node).(fast.Node.LeftmostPtr') image.(image_records) = [] ->
  before.(node_valid_pairs) ≠ [] -> after.(node_valid_pairs) ≠ [] ->
  ~ all_crash_images_satisfy (snapshot_crash snapshots) (crash_image_old_or_new before after).
Proof.
  intros Hin Hempty Hold Hnew [_ Hall].
  assert (Hcut : snapshot_crash snapshots (Some image)) by (exists image; split; [reflexivity | exact Hin]).
  destruct (Hall (Some image) Hcut) as (survived & Heq & Hstate).
  injection Heq as Heq. subst survived.
  destruct Hstate as [Hstate | Hstate];
    destruct Hstate as (_ & _ & _ & _ & Hdecode & _);
    rewrite Hempty in Hdecode; congruence.                                                                      (* The empty result disagrees with either nonempty endpoint. *)
Qed.

Section WriterCallDurability.
Context `{hG : heapGS Σ, !ffi_semantics _ _}.

Definition node_snapshot_run : Type :=                                                                         (* The concrete execution proof supplies the histories of the generated call. *)
  lang.goose_lang.expr -> node_image -> option lang.goose_lang.val -> list node_image -> Prop.                  (* Record the starting image, optional return value, and images up to this cut. *)

Definition writer_call_snapshot_goal                                                                           (* State the whole-call obligation under word-store snapshots. *)
    (runs : node_snapshot_run) (call : lang.goose_lang.expr) (op : FastSpec.Op bool) : Prop :=
  forall before result after initial returned snapshots,                                                       (* Cover completed executions and interrupted prefixes. *)
    FastSpec.step op before result after ->                                                                     (* Fix the intended result and endpoints using the abstract spec. *)
    recoverable_node_image before initial.(image_node) initial.(image_records) ->                              (* Start from a node representing the old contents. *)
    runs call initial returned snapshots ->                                                                    (* Relate the snapshots to the whole generated call. *)
    all_crash_images_satisfy (snapshot_crash snapshots) (crash_image_old_or_new before after) /\                 (* Each observed image must represent one endpoint. *)
    match returned with
    | None => True                                                                                              (* There is no normal result to check at an interrupted cut. *)
    | Some v => v = (#result)%V /\                                                                              (* Check the actual return value and the image at return. *)
        let final := List.last snapshots initial in
        recoverable_node_image after final.(image_node) final.(image_records)
    end.

End WriterCallDurability.

(** The execution relation must cover every node image of the generated call in the single-writer scope, including while its cleanup
    helper runs. Use Section 6's live store triples to justify the word transitions. The snapshot model itself selects the crash image.
    Fences and flushes introduce no additional node images in this model. *)

Local Definition example_addr : loc := Loc 1 0.                                                                (* Give both calls the same non-nil node address. *)
Local Definition example_ptr20 : loc := Loc 2 0.                                                               (* Use a distinct non-nil pointer for key 20. *)
Local Definition example_ptr40 : loc := Loc 3 0.                                                               (* Use another non-nil pointer for key 40. *)
Local Definition example_record20 := fast.Record.mk (W64 20) example_ptr20.
Local Definition example_record40 := fast.Record.mk (W64 40) example_ptr40.
Local Definition example_sentinel := fast.Record.mk (W64 0) null.

Local Definition example_state (pairs : list (w64 * loc)) : FastSpec.State :=                                 (* Keep the address and capacity fixed across both updates. *)
  {| node_addr := example_addr; node_capacity := 2%nat; node_valid_pairs := pairs |}.

Local Definition example_one_pair := example_state [(W64 40, example_ptr40)].                                   (* Key 40 is the pair that must survive both updates. *)
Local Definition example_two_pairs := example_state [(W64 20, example_ptr20); (W64 40, example_ptr40)].           (* Key 20 is the pair added or removed. *)

Local Definition example_leaf (count direction : w64) (records : list fast.Record.t) : node_image :=           (* Use a capacity-two leaf with three record slots and no sibling. *)
  {| image_node := fast.Node.mk null (zero_val sync.Mutex.t) null                                               (* The leaf's leftmost pointer is nil. *)
         (slice.mk (Loc 4 0) (W64 3) (W64 3)) count (W64 2) direction;
     image_records := records |}.

Local Definition example_one_pair_image :=
  example_leaf (W64 1) (W64 0) [example_record40; example_sentinel; example_sentinel].

Local Definition example_two_pair_image :=
  example_leaf (W64 2) (W64 0) [example_record20; example_record40; example_sentinel].

Local Lemma example_one_pair_wf : state_wf example_one_pair.
Proof.
  unfold state_wf, example_one_pair, example_state. cbn.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - discriminate.
  - lia.
  - lia.
  - repeat constructor.                                                                                        (* A single key is sorted. *)
  - intros [Heq | Hin]; [discriminate | contradiction].                                                       (* Its pointer differs from nil. *)
  - constructor; [apply not_elem_of_nil | constructor].                                                      (* The pointer list has no duplicates. *)
Qed.

Local Lemma example_two_pairs_wf : state_wf example_two_pairs.
Proof.
  unfold state_wf, example_two_pairs, example_state. cbn.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - discriminate.
  - lia.
  - lia.
  - constructor; first (repeat constructor).                                                                 (* The tail has one key. *)
    constructor; [change (20 < 40)%Z; lia | constructor].                                                     (* The first key precedes key 40. *)
  - intros [Heq | [Heq | Hin]]; [discriminate | discriminate | contradiction].                                 (* Neither pointer is nil. *)
  - constructor.
    + rewrite not_elem_of_cons. split; [discriminate | apply not_elem_of_nil].                                 (* The two pointers differ. *)
    + constructor; [apply not_elem_of_nil | constructor].
Qed.

Local Lemma example_one_pair_clean :
  clean_node_image example_one_pair example_one_pair_image.(image_node) example_one_pair_image.(image_records).
Proof.
  unfold clean_node_image, recoverable_node_image. split.
  - split; first exact example_one_pair_wf.
    do 4 (split; first reflexivity).                                                                           (* Match sibling, capacity, list length, and decoded pairs. *)
    exists [example_record40], example_sentinel, [example_sentinel].
    split; first reflexivity. split; first reflexivity.
    split; first (cbn; intros [Heq | Hin]; [discriminate | contradiction]).                                    (* The only record before the sentinel is occupied. *)
    left. cbn. constructor.
    + rewrite not_elem_of_cons. split; [discriminate | apply not_elem_of_nil].
    + constructor; [apply not_elem_of_nil | constructor].
  - split; first reflexivity. exists example_sentinel. split; reflexivity.                                      (* The count and sentinel index are both one. *)
Qed.

Local Lemma example_two_pairs_clean :
  clean_node_image example_two_pairs example_two_pair_image.(image_node) example_two_pair_image.(image_records).
Proof.
  unfold clean_node_image, recoverable_node_image. split.
  - split; first exact example_two_pairs_wf.
    do 4 (split; first reflexivity).                                                                           (* Match sibling, capacity, list length, and decoded pairs. *)
    exists [example_record20; example_record40], example_sentinel, [].
    split; first reflexivity. split; first reflexivity.
    split; first (cbn; intros [Heq | [Heq | Hin]]; [discriminate | discriminate | contradiction]).              (* Both records before the sentinel are occupied. *)
    left. cbn. constructor.
    + do 2 rewrite not_elem_of_cons. repeat split; try discriminate. apply not_elem_of_nil.
    + exact (proj2 (proj2 (proj2 (proj2 (proj2 example_two_pairs_wf))))).                                        (* Reuse distinctness of the two record pointers. *)
  - split; first reflexivity. exists example_sentinel. split; reflexivity.                                      (* The count and sentinel index are both two. *)
Qed.


(** ** 7. Insert *)

(** MailTriples.v: [deliver_refinement] prepares the message in a spool file. A name collision makes delivery retry. A successful link adds the complete
    message to the mailbox and the proof takes the corresponding abstract delivery step. Removing the temporary path is a separate concrete step. *)

(** Durability.v: Fix the endpoints using [FastSpec.step]. Check every permitted image at each cut during the call. After the call returns,
    all permitted images must represent its ending state until the next update. The ending state has the sorted insertion on success and the
    original pairs when the node is full. These requirements also apply if a crash occurs during writer-invoked cleanup. *)

Definition insert_crash_cut addr key ptr before result after permitted : Prop :=                               (* State what must survive a crash at any one cut during an insert. *)
  FastSpec.step (FASTInsert addr key ptr) before result after /\                                                (* Fix the two endpoints and the would-be return value using the abstract insert rule. *)
  all_crash_images_satisfy permitted (crash_image_old_or_new before after).                                     (* Every outcome that storage permits at this cut represents one of those two states. *)

Definition insert_return_crash_cut addr key ptr before result after permitted : Prop :=                        (* State what must survive a crash after insert returns and before another update. *)
  FastSpec.step (FASTInsert addr key ptr) before result after /\                                                (* Check the actual return value and the abstract ending state together. *)
  all_crash_images_satisfy permitted (FastSpec.recoverable_node_image after).                                   (* Every outcome represents the ending state, even before another writer runs cleanup. *)

Lemma full_insert_crash_cut addr key ptr before after permitted :                                               (* If insert would return false on a full node, every surviving image must represent its starting contents. *)
  FastSpec.step (FASTInsert addr key ptr) before false after ->                                                  (* Take the false return and the ending state from the abstract insert rule. *)
  (insert_crash_cut addr key ptr before false after permitted <->                                               (* Compare the general during-insert guarantee with the full-node case. *)
   all_crash_images_satisfy permitted (FastSpec.recoverable_node_image before)).                                 (* Require the starting contents at every outcome the storage contract permits at this cut. *)
Proof.
  intros Hstep.
  pose proof (proj1 (insert_step_full_iff _ _ _ _ _) Hstep) as (_ & _ & _ & _ & _ & _ & Heq).                     (* A full-node insert leaves the abstract state unchanged. *)
  subst after.                                                                                                 (* Both endpoints now refer to before. *)
  unfold insert_crash_cut, all_crash_images_satisfy, crash_image_old_or_new.                                     (* Expose the permitted outcomes and the two alternatives for each image. *)
  split.
  - intros (_ & Hex & Hall).                                                                                    (* Use the allowed outcomes from the during-insert guarantee. *)
    split; first exact Hex.                                                                                     (* Retain the witness that at least one outcome is permitted. *)
    intros outcome Hpermitted.
    destruct (Hall outcome Hpermitted) as (image & Himage & Hcontents).                                         (* Take the image and its proof of either endpoint. *)
    exists image. split; first exact Himage.
    destruct Hcontents as [Hold | Hnew]; assumption.                                                            (* Either endpoint gives the starting contents. *)
  - intros (Hex & Hall).                                                                                        (* Start with every permitted image representing before. *)
    split; first exact Hstep.                                                                                   (* Supply the abstract full-node step. *)
    split; first exact Hex.                                                                                     (* Retain the witness that at least one outcome is permitted. *)
    intros outcome Hpermitted.
    destruct (Hall outcome Hpermitted) as (image & Himage & Hrecoverable).                                      (* Take the surviving image and its recoverable starting contents. *)
    exists image. split; first exact Himage.
    left. exact Hrecoverable.                                                                                   (* The starting contents satisfy the old-state alternative. *)
Qed.

(** Original fast.go replay: For [FASTInsert] on a leaf containing key 40, cleanup finds the sentinel at slot one and writes Cnt = 1.
    The sibling pointer is nil, there is room, and the direction is already even. The sentinel moves to slot two. The loop's only
    iteration sees 40 > 20 and copies the pair to slot one. The loop ends with inserted false, so the slot-zero branch copies the
    nil leftmost pointer before installing the new pair. The function then updates Cnt and returns true. *)

Local Definition front_insert_writes : list node_word_store :=                                                (* The node stores in this instance of the generated insert body. *)
  [StoreCount (W64 1); StorePointer 2 null; StorePointer 1 example_ptr40; StoreKey 1 (W64 40);
   StorePointer 0 null; StoreKey 0 (W64 20); StorePointer 0 example_ptr20; StoreCount (W64 2)].

Local Definition front_insert_bad_image :=                                                                     (* Cut immediately after [Records[0].Ptr = LeftmostPtr]. *)
  example_leaf (W64 1) (W64 0) [fast.Record.mk (W64 40) null; example_record40; example_sentinel].

Corollary FASTInsert_front_snapshot_counterexample :                                                           (* This execution's word-store snapshots violate insert durability. *)
  exists snapshots,
    node_store_snapshots example_one_pair_image front_insert_writes = Some snapshots /\                        (* Use the store sequence through the successful return. *)
    clean_node_image example_one_pair example_one_pair_image.(image_node) example_one_pair_image.(image_records) /\
    FastSpec.step (FASTInsert example_addr (W64 20) example_ptr20) example_one_pair true example_two_pairs /\   (* A valid insert must change [40] to [20; 40]. *)
    ~ insert_crash_cut example_addr (W64 20) example_ptr20 example_one_pair true example_two_pairs
        (snapshot_crash snapshots).                                                                             (* Some allowed snapshot represents neither state. *)
Proof.
  eexists. split; first reflexivity.                                                                             (* Evaluate the listed stores to obtain the full sequence of images. *)
  split; first exact example_one_pair_clean.                                                                    (* The example starts from a clean leaf. *)
  split.
  - apply (proj2 (insert_step_success_iff _ _ _ _ _)).
    refine (conj example_one_pair_wf (conj eq_refl (conj _ (conj _ (conj _ (conj _ _)))))).
    + vm_compute; reflexivity.                                                                                 (* The requested key 20 is absent. *)
    + discriminate.                                                                                             (* The new pointer is non-nil. *)
    + cbn. intros [Heq | Hin]; [discriminate | contradiction].                                                 (* It differs from the stored pointer of key 40. *)
    + change (1 < 2)%nat. lia.                                                                                  (* The node has room. *)
    + vm_compute; reflexivity.                                                                                 (* The abstract insertion puts key 20 before key 40. *)
  - intros [_ Hsafe].
    eapply (empty_snapshot_rejects_update _ _ _ front_insert_bad_image); last exact Hsafe.
    + vm_compute. tauto.                                                                                        (* The nil store at slot zero occurs in the replayed trace. *)
    + apply valid_pairs_both_pointers_nil_stops.                                                                (* Decoding stops before reaching the copy of key 40. *)
    + discriminate.                                                                                             (* [40] is nonempty. *)
    + discriminate.                                                                                             (* [20; 40] is nonempty. *)
Qed.

Section InsertCallDurability.
Context `{hG : heapGS Σ, !ffi_semantics _ _}.

Definition FASTInsert_snapshot_goal (runs : node_snapshot_run) (addr : loc) (key : w64) (ptr : loc) : Prop :=   (* State the desired guarantee around the whole generated insert. *)
  writer_call_snapshot_goal runs (fast.FASTInsertⁱᵐᵖˡ #addr #key #ptr)%E (FASTInsert addr key ptr).

(** Include the entry image and the image after every executed node-word store, including stores in cleanup. A proof about the
    generated call must establish that [runs] records these images for every execution prefix. At a store, derive the next image
    from the concrete assignment and use the insert loop invariant to show it represents an abstract endpoint. *)
Lemma FASTInsert_prefix_snapshots runs addr key ptr before result after initial returned snapshots :
  FASTInsert_snapshot_goal runs addr key ptr ->
  FastSpec.step (FASTInsert addr key ptr) before result after ->
  recoverable_node_image before initial.(image_node) initial.(image_records) ->
  runs (fast.FASTInsertⁱᵐᵖˡ #addr #key #ptr)%E initial returned snapshots ->
  Forall (fun image => crash_image_old_or_new before after image.(image_node) image.(image_records)) snapshots.
Proof.
  intros Hgoal Hstep Hinitial Hrun.
  destruct (Hgoal _ _ _ _ _ _ Hstep Hinitial Hrun) as [[_ Hall] _].
  apply List.Forall_forall. intros image Hin.
  assert (Hcut : snapshot_crash snapshots (Some image)) by (exists image; split; [reflexivity | exact Hin]).
  destruct (Hall (Some image) Hcut) as (survived & Heq & Hsafe).
  injection Heq as Heq. subst survived. exact Hsafe.
Qed.

Corollary FASTInsert_whole_call_snapshot_goal_rejected runs :                                                  (* Any execution relation that includes this insert run refutes the whole-call goal. *)
  (forall snapshots, node_store_snapshots example_one_pair_image front_insert_writes = Some snapshots ->
    runs (fast.FASTInsertⁱᵐᵖˡ #example_addr #(W64 20) #example_ptr20)%E example_one_pair_image
      (Some (#true)%V) snapshots) ->                                                                             (* Hypothetical link to the old trace. The fixed writer installs a non-nil marker before shifting. *)
  ~ FASTInsert_snapshot_goal runs example_addr (W64 20) example_ptr20.
Proof.
  intros Hrun Hgoal.
  destruct FASTInsert_front_snapshot_counterexample as (snapshots & Hwrites & Hstart & Hstep & Hreject).
  pose proof (Hgoal _ _ _ _ _ _ Hstep (proj1 Hstart) (Hrun snapshots Hwrites)) as [Hsafe _].
  apply Hreject. split; assumption.                                                                             (* The whole-call claim would require the rejected snapshot to pass. *)
Qed.

End InsertCallDurability.

(** ** 8. Delete *)

(** MailAPILemmas.v: [delete_step_inv] gives the proof the existing message and the caller's mailbox status. *)

(** MailTriples.v: [delete_refinement] uses those facts to connect the abstract removal to [wp_delete] on the concrete directory entry, then
    reestablishes the mailbox invariant. *)

(** Durability.v: Fix the endpoints using [FastSpec.step]. Check every permitted image at each cut during the call. After the call returns,
    all permitted images must represent its ending state until the next update. The ending state removes the requested pair on success and keeps
    the original pairs when the key is absent. These requirements also apply if a crash occurs during writer-invoked cleanup. *)

Definition delete_crash_cut addr key before result after permitted : Prop :=                                   (* State what must survive a crash at any one cut during a delete. *)
  FastSpec.step (FASTDelete addr key) before result after /\                                                    (* Fix the two endpoints and the would-be return value using the abstract delete rule. *)
  all_crash_images_satisfy permitted (crash_image_old_or_new before after).                                     (* Every outcome that storage permits at this cut represents one of those two states. *)

Definition delete_return_crash_cut addr key before result after permitted : Prop :=                            (* State what must survive a crash after delete returns and before another update. *)
  FastSpec.step (FASTDelete addr key) before result after /\                                                    (* Check the actual return value and the abstract ending state together. *)
  all_crash_images_satisfy permitted (FastSpec.recoverable_node_image after).                                   (* Every outcome represents the ending state, even before another writer runs cleanup. *)

Lemma missing_delete_crash_cut addr key before after permitted :                                                (* If delete would return false for an absent key, every surviving image must represent its starting contents. *)
  FastSpec.step (FASTDelete addr key) before false after ->                                                     (* Take the false return and the ending state from the abstract delete rule. *)
  (delete_crash_cut addr key before false after permitted <->                                                   (* Compare the general during-delete guarantee with the absent-key case. *)
   all_crash_images_satisfy permitted (FastSpec.recoverable_node_image before)).                                 (* Require the starting contents at every outcome the storage contract permits at this cut. *)
Proof.
  intros Hstep.
  pose proof (proj1 (delete_step_missing_iff _ _ _ _) Hstep) as (_ & _ & _ & Heq).                              (* Deleting an absent key leaves the abstract state unchanged. *)
  subst after.                                                                                                 (* Both endpoints now refer to before. *)
  unfold delete_crash_cut, all_crash_images_satisfy, crash_image_old_or_new.                                     (* Expose the permitted outcomes and the two alternatives for each image. *)
  split.
  - intros (_ & Hex & Hall).                                                                                    (* Use the allowed outcomes from the during-delete guarantee. *)
    split; first exact Hex.                                                                                     (* Retain the witness that at least one outcome is permitted. *)
    intros outcome Hpermitted.
    destruct (Hall outcome Hpermitted) as (image & Himage & Hcontents).                                         (* Take the image and its proof of either endpoint. *)
    exists image. split; first exact Himage.
    destruct Hcontents as [Hold | Hnew]; assumption.                                                            (* Either endpoint gives the starting contents. *)
  - intros (Hex & Hall).                                                                                        (* Start with every permitted image representing before. *)
    split; first exact Hstep.                                                                                   (* Supply the abstract absent-key step. *)
    split; first exact Hex.                                                                                     (* Retain the witness that at least one outcome is permitted. *)
    intros outcome Hpermitted.
    destruct (Hall outcome Hpermitted) as (image & Himage & Hrecoverable).                                      (* Take the surviving image and its recoverable starting contents. *)
    exists image. split; first exact Himage.
    left. exact Hrecoverable.                                                                                   (* The starting contents satisfy the old-state alternative. *)
Qed.

(** Original fast.go replay: For [FASTDelete] on a leaf containing keys 20 and 40, cleanup finds the sentinel at slot two and writes Cnt = 2.
    The search finds key 20 at index zero, so leftPtr is nil. The counter advances from zero to one and the pointer store copies
    leftPtr into slot zero. The first shift copies key 40 and its pointer to slot zero. The next iteration moves the sentinel to slot
    one, updates Cnt, and returns true. *)

Local Definition first_delete_writes : list node_word_store :=                                                (* The node stores in this instance of the generated delete body. *)
  [StoreCount (W64 2); StoreDirection (W64 1); StorePointer 0 null;
   StoreKey 0 (W64 40); StorePointer 0 example_ptr40; StorePointer 1 null; StoreCount (W64 1)].

Local Definition first_delete_bad_image :=                                                                     (* Cut immediately after [Records[index].Ptr = leftPtr]. *)
  example_leaf (W64 2) (W64 1) [fast.Record.mk (W64 20) null; example_record40; example_sentinel].

Corollary FASTDelete_first_snapshot_counterexample :                                                           (* This execution's word-store snapshots violate delete durability. *)
  exists snapshots,
    node_store_snapshots example_two_pair_image first_delete_writes = Some snapshots /\                        (* Use the store sequence through the successful return. *)
    clean_node_image example_two_pairs example_two_pair_image.(image_node) example_two_pair_image.(image_records) /\
    FastSpec.step (FASTDelete example_addr (W64 20)) example_two_pairs true example_one_pair /\                 (* A valid delete must change [20; 40] to [40]. *)
    ~ delete_crash_cut example_addr (W64 20) example_two_pairs true example_one_pair
        (snapshot_crash snapshots).                                                                             (* Some allowed snapshot represents neither state. *)
Proof.
  eexists. split; first reflexivity.                                                                             (* Evaluate the listed stores to obtain the full sequence of images. *)
  split; first exact example_two_pairs_clean.                                                                   (* The example starts from a clean leaf. *)
  split.
  - apply (proj2 (delete_step_success_iff _ _ _ _)).
    refine (conj example_two_pairs_wf (conj eq_refl (conj _ _))).
    + exists example_ptr20. now left.                                                                           (* The target pair is present in the first slot. *)
    + vm_compute; reflexivity.                                                                                 (* The abstract deletion retains key 40. *)
  - intros [_ Hsafe].
    eapply (empty_snapshot_rejects_update _ _ _ first_delete_bad_image); last exact Hsafe.
    + vm_compute. tauto.                                                                                        (* The nil store at slot zero occurs in the replayed trace. *)
    + apply valid_pairs_both_pointers_nil_stops.                                                                (* Decoding stops before reaching the surviving key 40. *)
    + discriminate.                                                                                             (* [20; 40] is nonempty. *)
    + discriminate.                                                                                             (* [40] is nonempty. *)
Qed.

Section DeleteCallDurability.
Context `{hG : heapGS Σ, !ffi_semantics _ _}.

Definition FASTDelete_snapshot_goal (runs : node_snapshot_run) (addr : loc) (key : w64) : Prop :=              (* State the desired guarantee around the whole generated delete. *)
  writer_call_snapshot_goal runs (fast.FASTDeleteⁱᵐᵖˡ #addr #key)%E (FASTDelete addr key).

Corollary FASTDelete_whole_call_snapshot_goal_rejected runs :                                                  (* Any execution relation that includes this delete run refutes the whole-call goal. *)
  (forall snapshots, node_store_snapshots example_two_pair_image first_delete_writes = Some snapshots ->
    runs (fast.FASTDeleteⁱᵐᵖˡ #example_addr #(W64 20))%E example_two_pair_image
      (Some (#true)%V) snapshots) ->                                                                             (* Hypothetical link to the old trace. The fixed writer installs a non-nil marker before shifting. *)
  ~ FASTDelete_snapshot_goal runs example_addr (W64 20).
Proof.
  intros Hrun Hgoal.
  destruct FASTDelete_first_snapshot_counterexample as (snapshots & Hwrites & Hstart & Hstep & Hreject).
  pose proof (Hgoal _ _ _ _ _ _ Hstep (proj1 Hstart) (Hrun snapshots Hwrites)) as [Hsafe _].
  apply Hreject. split; assumption.                                                                             (* The whole-call claim would require the rejected snapshot to pass. *)
Qed.

End DeleteCallDurability.

(** ** 9. Cleanup and a second crash *)

(** MailRefinement.v: [recv_triple] proves that [MailServer.Recover] can list the spool, delete the remaining temporary paths, and restore the resources
    for ordinary execution. [crash_inv_preserve_crash] also handles a crash while recovery is incomplete. Delivered messages remain in their mailboxes. *)

(** Durability.v: Start [FASTRecover] with the particular sequence that survived the first crash. Show that its sentinel scan, removal of keys between
    duplicate pointers, and metadata updates preserve that sequence at every crash cut. A completed cleanup should establish [clean_node_image] for
    the same state. If cleanup crashes, the node must again be recoverable with those same pairs. Prove this helper's contract once and use it inside
    both writers. The post-crash state already has a meaning before either writer arrives. *)

Section CleanupCallDurability.
Context `{hG : heapGS Σ, !ffi_semantics _ _}.
Context {sem : go.Semantics}.

Definition wpc_FASTRecover_goal                                                                                 (* Name the cleanup proof target shared by insert and delete. *)
    (storage_owns : heapGS Σ -> loc -> node_image -> iProp Σ)
    (writer_owns : loc -> FastSpec.State -> iProp Σ) (addr : loc) : Prop :=
  forall (state : FastSpec.State) (image : node_image) (entry_outcomes : option node_image -> Prop),              (* Start from the particular abstract state that the current image represents. *)
  state.(FastSpec.node_addr) = addr ->                                                                          (* The state refers to the node the writer is cleaning. *)
  recoverable_node_image state image.(image_node) image.(image_records) ->                                       (* The starting image may still contain a duplicate pointer or stale metadata. *)
  ⊢ (own_Mutex addr.[fast.Node.t, "Lock"] ∗ node_ownership addr image ∗ writer_owns addr state ∗                (* The caller already holds the writer mutex and owns the fields and records. *)
     node_crash_inv storage_owns addr entry_outcomes (recoverable_node_image state)) -∗                          (* The starting abstract contents are durable. *)
  WPC (fast.FASTRecoverⁱᵐᵖˡ #addr) @ ⊤                                                                         (* Check the entire generated cleanup helper. *)
  {{ v, ⌜v = (#())%V⌝ ∗ own_Mutex addr.[fast.Node.t, "Lock"] ∗ writer_owns addr state ∗                         (* Return unit and the same writer authority and lock token. *)
      (∃ (cleaned : node_image) (return_outcomes : option node_image -> Prop),                                   (* Identify the cleaned live image and the allowed storage outcomes at return. *)
        ⌜clean_node_image state cleaned.(image_node) cleaned.(image_records)⌝ ∗ node_ownership addr cleaned ∗    (* Return a clean live image with the same abstract contents. *)
         node_crash_inv storage_owns addr return_outcomes (recoverable_node_image state)) }}                     (* After cleanup returns, each surviving image must still represent that state. *)
  {{ ∃ cut_outcomes : option node_image -> Prop,                                                                (* Use the storage outcomes at the interrupted cut. *)
       node_crash_inv storage_owns addr cut_outcomes (recoverable_node_image state) }}.                          (* If cleanup crashes, restart gets the very same abstract contents. *)

End CleanupCallDurability.

(* ====================================================================== *)
(** * Part III — What the completed proof would establish *)
(* ====================================================================== *)

(** ** 10. Operation returns, end of execution, and the final theorem *)

(** MailAPI.v: [finish_step] specifies the end-of-run transition. [finish_step_val] and [finish_step_non_err] establish that it has an outcome
    from every abstract state and rules out an error outcome. *)

(** MailRefinement.v: [refinement_base_triples] collects the proofs for Open, Pickup, Deliver, Delete, Lock, Unlock, and client data operations.
    [exec_inv_preserve_finish] handles the end-of-run boundary. [mRT] supplies the model and invariants.
    In [mRO], [einv_persist] and [cinv_persist] show that threads can share the Iris invariant assertions. Physical durability comes from the crash
    semantics. [exec_inv_source_ctx] gives access to the abstract execution, and [recsingle] identifies the registered recovery procedure.
    With the initialization, operation, crash, recovery, and finish obligations discharged, [goose_refinement mRT mRO] yields
    [mail_crash_refinement_seq]: under its initial-state, client, compilation, and safety hypotheses, a concrete returning execution with recovery
    has an abstract execution returning the same result. *)

(** Durability.v: Assemble the insert, delete, and cleanup proofs into a single-node theorem under the stated persistence and access assumptions.
    During an update every permitted crash cut leaves the complete old or new contents. After a successful return, a crash at any time before the
    next update must still yield the new contents, including when no writer has arrived to run cleanup.
    Later cleanup, including interrupted cleanup, preserves whichever contents survived. The reader's during-call witness belongs in [Concurrency.v].
    A future combined refinement would also have to connect those results over the same executions. *)
