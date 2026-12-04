From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
Import ListNotations.

Local Open Scope Z_scope.

(* The root contract. This file is the whole statement a proof is
   accepted against. Every name a statement mentions is defined here, so a
   submission supplies only the artifact bytes and a proof of each milestone
   statement it proves. `accepted`, at the end, is their conjunction. *)

(* Byte I/O interface, one byte per call.
   read_byte returns a byte from 0 through 255, -1 at end of input, or -2 on
   failure. write_byte takes one byte and returns 0 when the host reports it
   written, or 1 on failure. Commands such as cat state their own contracts
   in terms of these results. *)
Inductive read_event :=
| NextByte (value : Byte.byte)
| EndOfInput
| ReadError.

Definition read_result (event : read_event) : Z :=
  match event with
  | NextByte value => Z.of_N (Byte.to_N value)
  | EndOfInput => -1
  | ReadError => -2
  end.

Definition write_result (written : bool) : Z := if written then 0 else 1.

Example end_of_input_is_minus_one : read_result EndOfInput = -1.
Proof. reflexivity. Qed.

Example nul_reads_as_zero : read_result (NextByte Byte.x00) = 0.
Proof. reflexivity. Qed.

(* Argument interface, one byte per call. The adapter's argument list
   excludes the program name: argument 0 is the first argument after it.
   arg_count returns the number of arguments. arg_byte takes an argument
   index and a byte position, both read as unsigned i32 values, and returns
   that byte from 0 through 255, or -1 when the index or the position is out
   of range. Arguments are byte strings; the WASI adapter's arguments contain
   no NUL byte. Commands such as head state their own contracts in terms of
   these results. *)
Definition arg_count_result (args : list (list Byte.byte)) : Z :=
  Z.of_nat (List.length args).

Definition arg_byte_result (args : list (list Byte.byte)) (index position : N) : Z :=
  match nth_error args (N.to_nat index) with
  | Some arg =>
      match nth_error arg (N.to_nat position) with
      | Some value => Z.of_N (Byte.to_N value)
      | None => -1
      end
  | None => -1
  end.

Example past_the_last_byte :
  arg_byte_result [[Byte.x2d; Byte.x6e]] 0 2 = -1.
Proof. reflexivity. Qed.

Example past_the_last_argument :
  arg_byte_result [[Byte.x2d; Byte.x6e]] 1 0 = -1.
Proof. reflexivity. Qed.

(* Exit interface, the root.exit milestone. A command ends by passing its
   status to root's exit export. Status 0 is success and 1 is the generic
   failure. Commands may use other failure statuses, such as 2 for a usage
   error, up to 125. Wasmtime rejects larger codes for proc_exit, and
   WASI 0.2's wasi:cli/exit keeps only success or failure. The adapter maps a
   status to the host; root only forwards it. *)
Definition exit_success : Z := 0.
Definition exit_failure : Z := 1.

Definition exit_status_in_range (status : Z) : Prop := 0 <= status <= 125.

(* The status for a command that reports only success or failure, as cat's
   copy and head do today. *)
Definition command_status (failed : bool) : Z :=
  if failed then exit_failure else exit_success.

Example failure_is_one : command_status true = 1.
Proof. reflexivity. Qed.

Example statuses_in_range :
  exit_status_in_range (command_status false) /\ exit_status_in_range (command_status true).
Proof. unfold exit_status_in_range; simpl; split; split; discriminate. Qed.

(* File interface, the root.preopens milestone. A command opens the file
   named by one of its arguments, relative to one of the host's preopened
   directories, and reads or writes it one byte per call through a handle.
   The interface needs no shared memory: the path is an argument index, as
   in arg_byte, and the adapter reads the path's bytes itself.

   open_arg takes a preopen index, an argument index and a mode, all read as
   unsigned i32 values. Preopen 0 is the first preopened directory. It
   returns a handle from 0 through 2^31 - 1, or a negative error code.
   read_file takes a handle and returns a byte, -1 at end of file or -2 on
   failure, as read_byte does. write_file takes a handle and a byte and
   returns 0 or 1, as write_byte does. close_file takes a handle and returns
   0 when the host reports it closed, or 1 on failure. *)
Inductive open_mode :=
| ReadExisting   (* read an existing regular file *)
| WriteTruncate  (* write, creating the file or truncating it *)
| WriteAppend.   (* write at the end, creating the file if absent *)

Definition mode_code (mode : open_mode) : Z :=
  match mode with ReadExisting => 0 | WriteTruncate => 1 | WriteAppend => 2 end.

Inductive open_event :=
| Opened (handle : N)
| NotFound   (* no file at the path, or no parent directory *)
| Denied     (* the host or its preopen forbids the access *)
| BadPath    (* the argument is absent or outside path_ok *)
| NoPreopen  (* no preopened directory with that index *)
| OpenFailed (* any other failure, such as a directory opened for reading *).

Definition handle_in_range (handle : N) : Prop := (handle < 2 ^ 31)%N.

Definition open_result (event : open_event) : Z :=
  match event with
  | Opened handle => Z.of_N handle
  | NotFound => -1
  | Denied => -2
  | BadPath => -3
  | NoPreopen => -4
  | OpenFailed => -5
  end.

Definition close_result (closed : bool) : Z := if closed then 0 else 1.

Example missing_is_minus_one : open_result NotFound = -1.
Proof. reflexivity. Qed.

(* The restricted relative-path grammar. A path is a nonempty sequence of
   components separated by single slashes. Each component is nonempty, is
   neither "." nor "..", and contains no NUL byte. So a path can't be
   absolute, can't climb out of its preopen by name, and has no empty,
   leading or trailing component. Symbolic links are resolved by the host
   under its own sandbox rules. *)
Definition slash := Byte.x2f.
Definition dot := Byte.x2e.

Fixpoint components_from (current : list Byte.byte) (path : list Byte.byte)
  : list (list Byte.byte) :=
  match path with
  | [] => [List.rev current]
  | b :: rest =>
      if Byte.eqb b slash then List.rev current :: components_from [] rest
      else components_from (b :: current) rest
  end.

Definition components (path : list Byte.byte) := components_from [] path.

Definition component_ok (component : list Byte.byte) : bool :=
  match component with
  | [] => false
  | [d] => negb (Byte.eqb d dot) && negb (Byte.eqb d Byte.x00)
  | [d1; d2] =>
      negb (Byte.eqb d1 dot && Byte.eqb d2 dot) &&
      negb (Byte.eqb d1 Byte.x00) && negb (Byte.eqb d2 Byte.x00)
  | _ => List.forallb (fun b => negb (Byte.eqb b Byte.x00)) component
  end.

Definition path_ok (path : list Byte.byte) : bool :=
  List.forallb component_ok (components path).

Example nested_path_ok : path_ok (list_byte_of_string "dir/a.txt") = true.
Proof. reflexivity. Qed.

Example three_dots_ok : path_ok (list_byte_of_string "...") = true.
Proof. reflexivity. Qed.

Example empty_path_rejected : path_ok [] = false.
Proof. reflexivity. Qed.

Example absolute_path_rejected : path_ok (list_byte_of_string "/etc/passwd") = false.
Proof. reflexivity. Qed.

Example parent_rejected : path_ok (list_byte_of_string "a/../b") = false.
Proof. reflexivity. Qed.

Example dot_rejected : path_ok (list_byte_of_string "./a") = false.
Proof. reflexivity. Qed.

Example trailing_slash_rejected : path_ok (list_byte_of_string "a/") = false.
Proof. reflexivity. Qed.

Example double_slash_rejected : path_ok (list_byte_of_string "a//b") = false.
Proof. reflexivity. Qed.

(* Shared vocabulary for statements about linked core Wasm modules. *)
Definition byte_name := String.list_byte_of_string.
Definition word (n : Wasm_int.Int32.int) : value := VAL_num (VAL_int32 n).
Definition invocation (address : funcaddr) (args : list value) :=
  v_to_e_list args ++ [AI_invoke address].

(* `exported m inst name address`: the module exports a function under
   this name and the instance resolves that export to this address. *)
Definition exported (m : module) (inst : moduleinst) (name : string) (address : funcaddr) :=
  exists index,
    In (Build_module_export (byte_name name) (MED_func index)) (mod_exports m) /\
    lookup_N (inst_funcs inst) index = Some address.

Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

(* `linked s m inst resolve`: inst is an instance of m in store s. Its
   function space is the imports followed by m's own functions, each stored
   with its decoded body. Every import is a function, and `resolve` fixes the
   address of the imports the statement depends on. All other instance
   fields (tables, memories, globals) are left unconstrained, so a proof
   cannot rely on them. *)
Definition linked (s : store_record) (m : module) (inst : moduleinst)
    (resolve : name -> name -> funcaddr -> Prop) : Prop :=
  inst_types inst = mod_types m /\
  exists imports own,
    inst_funcs inst = imports ++ own /\
    Forall2 (fun import address =>
      (exists type_index, imp_desc import = MID_func type_index) /\
      resolve (imp_module import) (imp_name import) address)
      (mod_imports m) imports /\
    Forall2 (fun func address =>
      exists type,
        lookup_N (mod_types m) (modfunc_type func) = Some type /\
        lookup_N (s_funcs s) address = Some (FC_func_native type inst func))
      (mod_funcs m) own.

End Linking.

(* root's byte I/O imports: root_host.read_byte and root_host.write_byte are
   the host adapter's functions. Any other import is linked to an arbitrary
   address. *)
Definition root_imports (adapter_read adapter_write : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root_host" ->
  (import_name = byte_name "read_byte" -> address = adapter_read) /\
  (import_name = byte_name "write_byte" -> address = adapter_write).

(* root's argument imports: root_host.arg_count and root_host.arg_byte are
   the host adapter's functions. Any other import is linked to an arbitrary
   address. *)
Definition root_arg_imports (adapter_count adapter_byte : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root_host" ->
  (import_name = byte_name "arg_count" -> address = adapter_count) /\
  (import_name = byte_name "arg_byte" -> address = adapter_byte).

(* All four adapter imports at once. *)
Definition root_all_imports (adapter_read adapter_write adapter_count adapter_byte : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  root_imports adapter_read adapter_write module_name import_name address /\
  root_arg_imports adapter_count adapter_byte module_name import_name address.

(* root's exit import: root_host.exit is the host adapter's function. Any
   other import is linked to an arbitrary address. *)
Definition root_exit_imports (adapter_exit : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root_host" ->
  import_name = byte_name "exit" -> address = adapter_exit.

(* All five adapter imports at once. *)
Definition root_every_import
    (adapter_read adapter_write adapter_count adapter_byte adapter_exit : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  root_all_imports adapter_read adapter_write adapter_count adapter_byte
    module_name import_name address /\
  root_exit_imports adapter_exit module_name import_name address.

(* root's file imports: root_host.open_file, root_host.read_file,
   root_host.write_file and root_host.close_file are the host adapter's
   functions. Any other import is linked to an arbitrary address. *)
Definition root_file_imports
    (adapter_open adapter_read_file adapter_write_file adapter_close : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root_host" ->
  (import_name = byte_name "open_file" -> address = adapter_open) /\
  (import_name = byte_name "read_file" -> address = adapter_read_file) /\
  (import_name = byte_name "write_file" -> address = adapter_write_file) /\
  (import_name = byte_name "close_file" -> address = adapter_close).

(* How a call to exit may end: it returns with no values, or it traps. A
   WASI Preview 1 proc_exit ends the run by unwinding the guest, which
   WasmCert models as a trap. A host that records the status and returns is
   also allowed. *)
Definition exit_end (final : list administrative_instruction) : Prop :=
  final = [] \/ final = [AI_trap].

(* A completion claim supplies a real path through the checkpoint. This is
   useful beyond exit: the checkpoint can be any promised host call. *)
Definition completes_through {state : Type} (runs : state -> state -> Prop)
    (start checkpoint : state) (outcome : state -> Prop) : Prop :=
  runs start checkpoint /\ exists finish, runs checkpoint finish /\ outcome finish.

(* A program that prints and then stalls can reach the checkpoint, but it
   cannot satisfy a completion claim. *)
Section CompletionRegression.
  Inductive state := BeforeOutput | AfterOutput | Halted.
  Inductive runs : state -> state -> Prop :=
  | print : runs BeforeOutput AfterOutput
  | stay : forall q, runs q q.

  Example a_conditional_exit_can_pass_when_exit_is_unavailable :
    forall finish, runs AfterOutput finish -> finish = Halted ->
                   runs BeforeOutput finish.
  Proof.
    intros finish Hrun ->. inversion Hrun.
  Qed.

  Example output_without_completion_is_rejected :
    ~ completes_through runs BeforeOutput AfterOutput (fun q => q = Halted).
  Proof.
    intros [_ [finish [Hrun ->]]]. inversion Hrun.
  Qed.
End CompletionRegression.

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* This capability is required of the linked exit operation at every
   ready state. It supplies a reduction and preserves already written
   bytes. It covers a host that returns and one that unwinds via a trap. *)
Definition exit_progress (stdout : host_state -> list Byte.byte)
    (ready : host_state * store_record -> Prop) (exit : funcaddr) : Prop :=
  forall mid status, ready mid ->
    exists (finish : host_state * store_record) final,
      exit_end final /\ stdout (fst finish) = stdout (fst mid) /\
      forall f, reduce_trans (fst mid, snd mid, f, invocation exit [status])
                             (fst finish, snd finish, f, final).

Definition exit_checkpoint (mid : host_state * store_record)
    (caller local : frame) (exit : funcaddr) (status : value) :=
  (fst mid, snd mid, caller, [AI_frame 0 local [AI_label 0 [] (invocation exit [status])]]).

(* The same execution reaches the exit invocation with the specified
   status and then ends with the required observable output. *)
Definition command_completes (start mid : host_state * store_record)
    (entry exit : funcaddr) (status : value)
    (stdout : host_state -> list Byte.byte) (output : list Byte.byte) : Prop :=
  exists local, forall caller,
    completes_through reduce_trans (fst start, snd start, caller, invocation entry [])
      (exit_checkpoint mid caller local exit status)
      (fun '(hs, _, f, final) => f = caller /\ exit_end final /\ stdout hs = output).

(* Non-vacuity: some store and instance satisfy every linking hypothesis of
   the statement at once, with all four adapter imports bound and all four
   exports present. Without it, a module that cannot be linked (no such
   export, a bad index, a non-function import) would satisfy the statement
   trivially. *)
Definition root_linkable (root_m : module) : Prop :=
  exists (s : store_record) root_inst adapter_read adapter_write adapter_count adapter_byte
         read write count byte,
    linked s root_m root_inst
      (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
    exported root_m root_inst "read_byte" read /\
    exported root_m root_inst "write_byte" write /\
    exported root_m root_inst "arg_count" count /\
    exported root_m root_inst "arg_byte" byte.

(* read_byte forwards to the adapter. Whenever the adapter's read, called
   from any frame, runs from a host state and store to a final state and an
   i32 result, calling root's read_byte export from any frame runs between
   the same states and returns the same result. *)
Definition read_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_read adapter_write entry,
    linked s root_m root_inst (root_imports adapter_read adapter_write) ->
    exported root_m root_inst "read_byte" entry ->
    forall hs hs' s' result,
      (forall f, reduce_trans (hs, s, f, invocation adapter_read [])
                              (hs', s', f, [v_to_e (word result)])) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [])
                     (hs', s', caller, [v_to_e (word result)]).

(* write_byte forwards its argument to the adapter and returns the
   adapter's result unchanged, for every i32 argument. *)
Definition write_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_read adapter_write entry,
    linked s root_m root_inst (root_imports adapter_read adapter_write) ->
    exported root_m root_inst "write_byte" entry ->
    forall hs hs' s' argument result,
      (forall f, reduce_trans (hs, s, f, invocation adapter_write [word argument])
                              (hs', s', f, [v_to_e (word result)])) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [word argument])
                     (hs', s', caller, [v_to_e (word result)]).

(* arg_count forwards to the adapter and returns its result unchanged. Only
   the two argument imports are pinned, so the export must not depend on the
   byte I/O imports. *)
Definition arg_count_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_count adapter_byte entry,
    linked s root_m root_inst (root_arg_imports adapter_count adapter_byte) ->
    exported root_m root_inst "arg_count" entry ->
    forall hs hs' s' result,
      (forall f, reduce_trans (hs, s, f, invocation adapter_count [])
                              (hs', s', f, [v_to_e (word result)])) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [])
                     (hs', s', caller, [v_to_e (word result)]).

(* arg_byte forwards both arguments to the adapter in order and returns the
   adapter's result unchanged, for every pair of i32 arguments. *)
Definition arg_byte_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_count adapter_byte entry,
    linked s root_m root_inst (root_arg_imports adapter_count adapter_byte) ->
    exported root_m root_inst "arg_byte" entry ->
    forall hs hs' s' index position result,
      (forall f, reduce_trans (hs, s, f, invocation adapter_byte [word index; word position])
                              (hs', s', f, [v_to_e (word result)])) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [word index; word position])
                     (hs', s', caller, [v_to_e (word result)]).

(* Non-vacuity for the root.exit milestone: some store and instance bind all
   five adapter imports at once and present all five exports. *)
Definition root_exit_linkable (root_m : module) : Prop :=
  exists (s : store_record) root_inst
         adapter_read adapter_write adapter_count adapter_byte adapter_exit
         read write count byte exit,
    linked s root_m root_inst
      (root_every_import adapter_read adapter_write adapter_count adapter_byte adapter_exit) /\
    exported root_m root_inst "read_byte" read /\
    exported root_m root_inst "write_byte" write /\
    exported root_m root_inst "arg_count" count /\
    exported root_m root_inst "arg_byte" byte /\
    exported root_m root_inst "exit" exit.

(* exit forwards its status to the adapter unchanged, for every i32 status,
   and ends the way the adapter's call ends: it returns with no values when
   the adapter returns, and traps when the adapter traps. Only the exit
   import is pinned, so the export must not depend on the other imports. *)
Definition exit_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_exit entry,
    linked s root_m root_inst (root_exit_imports adapter_exit) ->
    exported root_m root_inst "exit" entry ->
    forall hs hs' s' status final,
      exit_end final ->
      (forall f, reduce_trans (hs, s, f, invocation adapter_exit [word status])
                              (hs', s', f, final)) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [word status])
                     (hs', s', caller, final).

(* Non-vacuity for the root.preopens milestone: some store and instance bind
   all nine adapter imports at once and present all nine exports. *)
Definition root_preopens_linkable (root_m : module) : Prop :=
  exists (s : store_record) root_inst
         adapter_read adapter_write adapter_count adapter_byte adapter_exit
         adapter_open adapter_read_file adapter_write_file adapter_close
         read write count byte exit open_arg read_file write_file close_file,
    linked s root_m root_inst (fun module_name import_name address =>
      root_every_import adapter_read adapter_write adapter_count adapter_byte adapter_exit
        module_name import_name address /\
      root_file_imports adapter_open adapter_read_file adapter_write_file adapter_close
        module_name import_name address) /\
    exported root_m root_inst "read_byte" read /\
    exported root_m root_inst "write_byte" write /\
    exported root_m root_inst "arg_count" count /\
    exported root_m root_inst "arg_byte" byte /\
    exported root_m root_inst "exit" exit /\
    exported root_m root_inst "open_arg" open_arg /\
    exported root_m root_inst "read_file" read_file /\
    exported root_m root_inst "write_file" write_file /\
    exported root_m root_inst "close_file" close_file.

(* open_arg forwards its preopen index, argument index and mode to the
   adapter in order and returns the adapter's result unchanged, for every
   triple of i32 arguments. Only the four file imports are pinned, so the
   export must not depend on the other imports. *)
Definition open_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_open adapter_read_file adapter_write_file adapter_close entry,
    linked s root_m root_inst
      (root_file_imports adapter_open adapter_read_file adapter_write_file adapter_close) ->
    exported root_m root_inst "open_arg" entry ->
    forall hs hs' s' dir arg mode result,
      (forall f, reduce_trans (hs, s, f, invocation adapter_open [word dir; word arg; word mode])
                              (hs', s', f, [v_to_e (word result)])) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [word dir; word arg; word mode])
                     (hs', s', caller, [v_to_e (word result)]).

(* read_file forwards its handle to the adapter and returns the adapter's
   result unchanged, for every i32 handle. *)
Definition read_file_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_open adapter_read_file adapter_write_file adapter_close entry,
    linked s root_m root_inst
      (root_file_imports adapter_open adapter_read_file adapter_write_file adapter_close) ->
    exported root_m root_inst "read_file" entry ->
    forall hs hs' s' handle result,
      (forall f, reduce_trans (hs, s, f, invocation adapter_read_file [word handle])
                              (hs', s', f, [v_to_e (word result)])) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [word handle])
                     (hs', s', caller, [v_to_e (word result)]).

(* write_file forwards its handle and byte to the adapter in order and
   returns the adapter's result unchanged, for every pair of i32 arguments. *)
Definition write_file_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_open adapter_read_file adapter_write_file adapter_close entry,
    linked s root_m root_inst
      (root_file_imports adapter_open adapter_read_file adapter_write_file adapter_close) ->
    exported root_m root_inst "write_file" entry ->
    forall hs hs' s' handle argument result,
      (forall f, reduce_trans (hs, s, f, invocation adapter_write_file [word handle; word argument])
                              (hs', s', f, [v_to_e (word result)])) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [word handle; word argument])
                     (hs', s', caller, [v_to_e (word result)]).

(* close_file forwards its handle to the adapter and returns the adapter's
   result unchanged, for every i32 handle. *)
Definition close_file_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_open adapter_read_file adapter_write_file adapter_close entry,
    linked s root_m root_inst
      (root_file_imports adapter_open adapter_read_file adapter_write_file adapter_close) ->
    exported root_m root_inst "close_file" entry ->
    forall hs hs' s' handle result,
      (forall f, reduce_trans (hs, s, f, invocation adapter_close [word handle])
                              (hs', s', f, [v_to_e (word result)])) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [word handle])
                     (hs', s', caller, [v_to_e (word result)]).

End Execution.

(* The root.io milestone. root_bytes is the submitted root.wasm, embedded
   by the replay environment. The proof is checked against this type exactly:

     Theorem io_accepted : RootContract.io root_bytes. *)
Definition io (root_bytes : list Byte.byte) : Prop :=
  exists root_m,
    run_parse_module root_bytes = Some root_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @root_linkable hfc memory root_m /\
      @read_forwards hfc memory runtime root_m /\
      @write_forwards hfc memory runtime root_m /\
      @arg_count_forwards hfc memory runtime root_m /\
      @arg_byte_forwards hfc memory runtime root_m.

(* The root.exit milestone. It adds exit forwarding, with all five adapter
   imports and exports linkable at once. The proof is checked against this
   type exactly:

     Theorem exit_accepted : RootContract.exit root_bytes. *)
Definition exit (root_bytes : list Byte.byte) : Prop :=
  exists root_m,
    run_parse_module root_bytes = Some root_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @root_exit_linkable hfc memory root_m /\
      @exit_forwards hfc memory runtime root_m.

(* The root.preopens milestone. It adds the file interface: open_arg,
   read_file, write_file and close_file forward to the adapter, with all
   nine adapter imports and exports linkable at once. The proof is checked
   against this type exactly:

     Theorem preopens_accepted : RootContract.preopens root_bytes. *)
Definition preopens (root_bytes : list Byte.byte) : Prop :=
  exists root_m,
    run_parse_module root_bytes = Some root_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @root_preopens_linkable hfc memory root_m /\
      @open_forwards hfc memory runtime root_m /\
      @read_file_forwards hfc memory runtime root_m /\
      @write_file_forwards hfc memory runtime root_m /\
      @close_file_forwards hfc memory runtime root_m.

(* root's headline: the conjunction of its milestones, in the order
   milestones.json lists them. The acceptance check requires this shape, and
   accepts root once every milestone's theorem is checked. A scope pull
   request adds a milestone by defining its statement above, adding it here
   and registering it in milestones.json. Proved milestones stay checked. *)
Definition accepted (root_bytes : list Byte.byte) : Prop :=
  io root_bytes /\ exit root_bytes /\ preopens root_bytes.
