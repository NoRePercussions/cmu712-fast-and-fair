(** * x86-TSO word accesses for FAST *)
From stdpp Require Import gmap.
From Demo Require Import fast.
From New.golang Require Import defn.

(** ** 1. Shared FAST fields and their addresses *)
Inductive fast_field_identifier :=
  | RecordKey (phys_record_addr : loc) | RecordPtr (phys_record_addr : loc)
  | NodeCount (node_addr : loc) | NodeDirection (node_addr : loc).

Definition fast_field_addr {ext : ffi_syntax} `{!GoSemanticsFunctions} (field : fast_field_identifier) : loc :=
  match field with
  | RecordKey phys_record_addr => phys_record_addr.[fast.Record.t, "Key"]
  | RecordPtr phys_record_addr => phys_record_addr.[fast.Record.t, "Ptr"]
  | NodeCount node_addr => node_addr.[fast.Node.t, "Cnt"]
  | NodeDirection node_addr => node_addr.[fast.Node.t, "SearchDirFlag"]
  end.

(** ** 2. Globally visible volatile memory and per-thread store buffers *)
Inductive word_value := Bits64 (bits : w64) | Pointer (ptr : loc).

Record x86_state := {
  (* Globally visible volatile values may still be lost on a crash.
     The name persistent_memory is reserved for values that survive a crash. *)
  globally_visible_volatile_memory : gmap loc word_value;
  (* Each thread keeps its issued stores here, oldest first, until they become globally visible. *)
  volatile_pending_stores_by_thread : gmap nat (list (loc * word_value));
}.

(* The x86 memory model starts with the supplied globally visible volatile memory contents
   and an empty store buffer for every thread. FAST initialization is separate,
   and the abstract map may already contain bindings.
   The model assumes aligned, non-overlapping published fields of the declared types. *)
Definition initial_x86_state (initial_globally_visible_volatile_memory : gmap loc word_value) : x86_state :=
  let initial_volatile_pending_stores_by_thread := ∅ in
  {| globally_visible_volatile_memory := initial_globally_visible_volatile_memory;
     volatile_pending_stores_by_thread := initial_volatile_pending_stores_by_thread |}.

(** ** 3. Load, issue, and publish *)
(* Read the newest pending store to this address from the calling thread.
   If there is none, read globally visible volatile memory. *)
Definition load_word (s : x86_state) (thread : nat) (addr : loc) : option word_value :=
  match List.find (fun store => bool_decide (store.1 = addr))
                  (rev (s.(volatile_pending_stores_by_thread) !!! thread)) with
  | Some (_, value) => Some value
  | None => s.(globally_visible_volatile_memory) !! addr
  end.

(* Append to the issuing thread's volatile store buffer. *)
Definition issue_store (s : x86_state) (thread : nat) (addr : loc) (value : word_value) : x86_state :=
  let queue := s.(volatile_pending_stores_by_thread) !!! thread in
  {| globally_visible_volatile_memory := s.(globally_visible_volatile_memory);
     volatile_pending_stores_by_thread := <[thread := queue ++ [(addr, value)]]> s.(volatile_pending_stores_by_thread) |}.

(* Between program accesses, hardware can move the oldest buffered store
   into globally visible volatile memory. *)
Definition publish_oldest_store (s : x86_state) (thread : nat) : option x86_state :=
  match s.(volatile_pending_stores_by_thread) !!! thread with
  | [] => None
  | (addr, value) :: rest =>
      Some {| globally_visible_volatile_memory := <[addr := value]> s.(globally_visible_volatile_memory);
              volatile_pending_stores_by_thread := <[thread := rest]> s.(volatile_pending_stores_by_thread) |}
  end.

(** ** 4. Interpret evaluated Goose field accesses under x86-TSO *)
Section goose_access.
Context {ext : ffi_syntax} {go_gctx : GoGlobalContext} `{!GoSemanticsFunctions}. (* Goose's external operation syntax context, global context, and semantic functions including field addr calculations*)

(* For an x86 word value of the kind stored in this field, return the field's
   Goose type paired with the corresponding Goose value. A mismatch yields None. *)
Definition word_value_to_typed_goose_value (field : fast_field_identifier) (word_val : word_value)
    : option (go.type * val) :=
  match field, word_val with
  | RecordPtr _, Pointer p => Some (go.PointerType go.byte, #p)
  | NodeCount _, Bits64 x => Some (go.int64, #x)
  | RecordKey _, Bits64 x | NodeDirection _, Bits64 x => Some (go.uint64, #x)
  | _, _ => None
  end.

(* Each rule relates a Goose memory-access expression at the field address to
   its Goose return value and the next x86 state. Justifying this interpretation for compiled
   accesses and establishing visibility across mutex handoff are separate obligations. *)
Inductive interpret_goose_access_under_x86 (thread : nat) (field : fast_field_identifier) (s : x86_state) :
    expr -> val -> x86_state -> Prop :=
  (* A Goose load returns the value corresponding to the x86 word this thread observes. *)
  | interpret_goose_load word_val goose_type goose_load_result :
      load_word s thread (fast_field_addr field) = Some word_val ->
      word_value_to_typed_goose_value field word_val = Some (goose_type, goose_load_result) ->
      interpret_goose_access_under_x86 thread field s
        (![goose_type] #(fast_field_addr field))%E goose_load_result s
  (* A Goose store returns unit and buffers the corresponding x86 word for this thread. *)
  | interpret_goose_store word_val goose_type goose_store_value :
      is_Some (s.(globally_visible_volatile_memory) !! fast_field_addr field) ->
      word_value_to_typed_goose_value field word_val = Some (goose_type, goose_store_value) ->
      interpret_goose_access_under_x86 thread field s
        (GoStore goose_type (#(fast_field_addr field), goose_store_value)%V) #()
        (issue_store s thread (fast_field_addr field) word_val).
End goose_access.
