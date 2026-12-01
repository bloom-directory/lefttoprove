From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String
  Relations.Relation_Operators.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Wasm Require Import instantiation_spec.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* Milestone 1: stdin-only byte copy through the root byte I/O interface,
   one byte per call. This file is the whole statement a proof is accepted
   against. Every name it mentions is defined here or in RootContract, so a
   submission supplies only the artifact bytes and a proof of `accepted`. *)

Inductive copy_outcome :=
| Copied (stdout : list Byte.byte)
| Failed (stdout : list Byte.byte).

Definition prepend (value : Byte.byte) (outcome : copy_outcome) : copy_outcome :=
  match outcome with
  | Copied stdout => Copied (value :: stdout)
  | Failed stdout => Failed (value :: stdout)
  end.

(* A successful write emits its byte. A failed one emits no byte at this
   abstract boundary. An incomplete trace has no specified final outcome. *)
Fixpoint copy_spec (reads : list read_event) (writes : list bool)
  : option copy_outcome :=
  match reads with
  | [] => None
  | EndOfInput :: _ => Some (Copied [])
  | ReadError :: _ => Some (Failed [])
  | NextByte value :: rest =>
      match writes with
      | [] => None
      | false :: _ => Some (Failed [])
      | true :: remaining => option_map (prepend value) (copy_spec rest remaining)
      end
  end.

Example preserves_nul :
  copy_spec [NextByte Byte.x00; NextByte Byte.x61; EndOfInput] [true; true]
  = Some (Copied [Byte.x00; Byte.x61]).
Proof. reflexivity. Qed.

Example preserves_prefix_on_write_error :
  copy_spec [NextByte Byte.x61; NextByte Byte.x62; EndOfInput] [true; false]
  = Some (Failed [Byte.x61]).
Proof. reflexivity. Qed.

Example preserves_prefix_on_read_error :
  copy_spec [NextByte Byte.x61; ReadError] [true] = Some (Failed [Byte.x61]).
Proof. reflexivity. Qed.

(* `copy` returns 0 after copying to end of input and 1 after a failure. *)
Definition status (outcome : copy_outcome) : Z :=
  match outcome with Copied _ => 0 | Failed _ => 1 end.

Definition written (outcome : copy_outcome) : list Byte.byte :=
  match outcome with Copied stdout | Failed stdout => stdout end.

(* The byte dialogue has a small host-independent transition system.
   Read and write failures are legal choices. A blocked host supplies no
   response, so liveness here concerns completed responses. *)
Inductive dialogue :=
| AwaitRead (remaining output : list Byte.byte)
| AwaitWrite (byte : Byte.byte) (remaining output : list Byte.byte)
| Done (outcome : copy_outcome).

Inductive response : dialogue -> dialogue -> Prop :=
| response_byte b rest out :
    response (AwaitRead (b :: rest) out) (AwaitWrite b rest out)
| response_eof out : response (AwaitRead [] out) (Done (Copied out))
| response_read_error input out : response (AwaitRead input out) (Done (Failed out))
| response_write b rest out :
    response (AwaitWrite b rest out) (AwaitRead rest (out ++ [b]))
| response_write_error b rest out :
    response (AwaitWrite b rest out) (Done (Failed out)).

Definition dialogue_valid input state :=
  match state with
  | AwaitRead remaining out => input = out ++ remaining
  | AwaitWrite b remaining out => input = out ++ b :: remaining
  | Done (Copied out) => input = out
  | Done (Failed out) => exists rest, input = out ++ rest
  end.

Definition all_responses : Prop :=
  forall input state, clos_refl_trans _ response (AwaitRead input []) state ->
    dialogue_valid input state /\ Acc (fun next now => response now next) state /\
    ((forall next, ~ response state next) -> exists outcome, state = Done outcome).

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).
Definition byte_value (b : Byte.byte) : value := i32 (Z.of_N (Byte.to_N b)).

(* cat's imports: root.read_byte and root.write_byte are root's exports.
   Other imports, such as root_host.fail for the command shim, are linked to
   arbitrary addresses, so `copy` must not depend on them. *)
Definition cat_imports (root_read root_write : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root" ->
  (import_name = byte_name "read_byte" -> address = root_read) /\
  (import_name = byte_name "write_byte" -> address = root_write).

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition machine := (host_state * store_record)%type.

(* Non-vacuity: some store and instances satisfy every linking hypothesis of
   the statement at once. *)
Definition cat_linkable (root_m cat_m : module) : Prop :=
  exists (s : store_record) root_inst cat_inst adapter_read adapter_write
         root_read root_write entry,
    linked s root_m root_inst (root_imports adapter_read adapter_write) /\
    linked s cat_m cat_inst (cat_imports root_read root_write) /\
    exported root_m root_inst "read_byte" root_read /\
    exported root_m root_inst "write_byte" root_write /\
    exported cat_m cat_inst "copy" entry.

Section Host.
(* The host model. stdin and stdout are any views of the host state as byte
   streams, and the adapter functions are any addresses. *)
Variables (stdin stdout : host_state -> list Byte.byte)
          (adapter_read adapter_write : funcaddr).

(* One adapter read, called from any frame, returns the encoded event.
   It leaves stdout alone. A byte is taken from the front of stdin; end of
   input happens only on empty stdin; a failed read consumes nothing. *)
Definition read_call (q : machine) (event : read_event) (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_read [])
                          (fst q', snd q', f, [v_to_e (i32 (read_result event))])) /\
  stdout (fst q') = stdout (fst q) /\
  match event with
  | NextByte b => stdin (fst q) = b :: stdin (fst q')
  | EndOfInput => stdin (fst q) = [] /\ stdin (fst q') = []
  | ReadError => stdin (fst q') = stdin (fst q)
  end.

(* One adapter write of byte b, called from any frame, returns the encoded
   result. It leaves stdin alone, and appends b to stdout when it reports
   success and nothing when it reports failure. *)
Definition write_call (q : machine) (b : Byte.byte) (ok : bool) (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_write [byte_value b])
                          (fst q', snd q', f, [v_to_e (i32 (write_result ok))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) ++ (if ok then [b] else []).

(* `serves good q reads writes q'`: starting in q, the host answers the
   reads and writes of a byte-at-a-time copy with these events, in states
   where `good` holds before every call, and ends in q'. The lists may run
   past the point where copying stops; copy_spec ignores the rest. *)
Inductive serves (good : machine -> Prop)
  : machine -> list read_event -> list bool -> machine -> Prop :=
| serves_end q q' reads writes :
    good q -> read_call q EndOfInput q' ->
    serves good q (EndOfInput :: reads) writes q'
| serves_read_error q q' reads writes :
    good q -> read_call q ReadError q' ->
    serves good q (ReadError :: reads) writes q'
| serves_write_error q mid q' b reads writes :
    good q -> read_call q (NextByte b) mid ->
    good mid -> write_call mid b false q' ->
    serves good q (NextByte b :: reads) (false :: writes) q'
| serves_byte q mid next q' b reads writes :
    good q -> read_call q (NextByte b) mid ->
    good mid -> write_call mid b true next ->
    serves good next reads writes q' ->
    serves good q (NextByte b :: reads) (true :: writes) q'.

Definition append_outcome initial outcome :=
  match outcome with
  | Copied bytes => Copied (initial ++ bytes)
  | Failed bytes => Failed (initial ++ bytes)
  end.

(* A completed adapter trace replayed by the command has the same
   observations in the abstract response protocol. *)
Definition trace_dialogues : Prop :=
  forall good q reads writes q' initial outcome,
    serves good q reads writes q' ->
    copy_spec reads writes = Some outcome ->
    clos_refl_trans _ response (AwaitRead (stdin (fst q)) initial)
      (Done (append_outcome initial outcome)).

End Host.

(* Both instances are linked in the state's store. *)
Definition cat_linked (root_m cat_m : module) (root_inst cat_inst : moduleinst)
    (adapter_read adapter_write root_read root_write : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst (root_imports adapter_read adapter_write) /\
  linked (snd q) cat_m cat_inst (cat_imports root_read root_write).

(* Every trace. For every host trace that keeps both instances linked,
   calling cat's `copy` export from any frame runs from the first to the last
   state of the trace and returns the status of copy_spec's outcome. stdout
   gains exactly the bytes written, which are a prefix of stdin, and after
   success they are all of stdin and stdin is empty. *)
Definition copies_traces (root_m cat_m : module) : Prop :=
  forall stdin stdout root_inst cat_inst
         adapter_read adapter_write root_read root_write entry,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported cat_m cat_inst "copy" entry ->
    forall q reads writes q',
      serves stdin stdout adapter_read adapter_write
        (cat_linked root_m cat_m root_inst cat_inst
           adapter_read adapter_write root_read root_write)
        q reads writes q' ->
      exists outcome,
        copy_spec reads writes = Some outcome /\
        (forall caller,
           reduce_trans (fst q, snd q, caller, invocation entry [])
                        (fst q', snd q', caller, [v_to_e (i32 (status outcome))])) /\
        stdout (fst q') = stdout (fst q) ++ written outcome /\
        (exists rest, stdin (fst q) = written outcome ++ rest) /\
        match outcome with
        | Copied copied => stdin (fst q) = copied /\ stdin (fst q') = []
        | Failed _ => True
        end.

(* Finite stdin. `ready` is any invariant the host keeps between calls that
   implies both instances are linked. From a ready state every read returns
   the next stdin byte, or -1 on empty stdin, and every write succeeds. Then
   calling `copy` from any ready state returns 0, stdout gains all of stdin,
   and stdin ends empty. *)
Definition copies_stdin (root_m cat_m : module) : Prop :=
  forall stdin stdout (ready : machine -> Prop) root_inst cat_inst
         adapter_read adapter_write root_read root_write entry,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported cat_m cat_inst "copy" entry ->
    (forall q, ready q ->
       cat_linked root_m cat_m root_inst cat_inst
         adapter_read adapter_write root_read root_write q) ->
    (forall q, ready q -> exists q', ready q' /\
       read_call stdin stdout adapter_read q
         (match stdin (fst q) with [] => EndOfInput | b :: _ => NextByte b end) q') ->
    (forall q b, ready q -> exists q', ready q' /\
       write_call stdin stdout adapter_write q b true q') ->
    forall q, ready q ->
      exists q',
        (forall caller,
           reduce_trans (fst q, snd q, caller, invocation entry [])
                        (fst q', snd q', caller, [v_to_e (i32 0)])) /\
        stdout (fst q') = stdout (fst q) ++ stdin (fst q) /\
        stdin (fst q') = [].

(* Models the platform's non-returning proc_exit(1) boundary. WasmCert
   represents a non-returning host call by AI_trap. The host state records
   the exit, which distinguishes it from an ordinary Wasm trap. *)
Definition exits_one (stdin stdout : host_state -> list Byte.byte)
    (exit_code : host_state -> option Z) (fail : funcaddr) (q q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation fail [])
                          (fst q', snd q', f, [AI_trap])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) /\
  exit_code (fst q') = Some 1%Z.

Definition command_linked (s : store_record) (cat_m : module) (cat_inst : moduleinst)
    (root_read root_write fail : funcaddr) : Prop :=
  linked s cat_m cat_inst (fun m n a =>
    cat_imports root_read root_write m n a /\
    (m = byte_name "root_host" -> n = byte_name "fail" -> a = fail)).

Definition entry_result (outcome : copy_outcome) : list administrative_instruction :=
  match outcome with Copied _ => [] | Failed _ => [AI_trap] end.

Definition command_traces (root_m cat_m : module) : Prop :=
  forall stdin stdout exit_code root_inst cat_inst
      adapter_read adapter_write root_read root_write copy start fail,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported cat_m cat_inst "copy" copy ->
    exported cat_m cat_inst "_start" start ->
    forall q reads writes copy_end,
      command_linked (snd q) cat_m cat_inst root_read root_write fail ->
      serves stdin stdout adapter_read adapter_write
        (cat_linked root_m cat_m root_inst cat_inst
           adapter_read adapter_write root_read root_write)
        q reads writes copy_end ->
      (forall bytes, copy_spec reads writes = Some (Failed bytes) ->
        exists q', exits_one stdin stdout exit_code fail copy_end q') ->
      exists outcome q',
        copy_spec reads writes = Some outcome /\
        (forall caller,
          reduce_trans (fst q, snd q, caller, invocation start [])
                       (fst q', snd q', caller, entry_result outcome)) /\
        stdout (fst q') = stdout (fst q) ++ written outcome /\
        (exists rest, stdin (fst q) = written outcome ++ rest) /\
        match outcome with
        | Copied bytes => q' = copy_end /\ stdin (fst q) = bytes /\ stdin (fst q') = []
        | Failed _ => exit_code (fst q') = Some 1%Z
        end.

Definition configuration := (host_state * store_record * frame * list administrative_instruction)%type.
Definition config_stream (view : host_state -> list Byte.byte) (c : configuration) :=
  let '(hs, _, _, _) := c in view hs.

Definition terminal (c : configuration) := forall next, ~ reduce_tuple c next.

Definition prefix (xs ys : list Byte.byte) := exists rest, ys = xs ++ rest.

Definition host_stdout_append (stdout : host_state -> list Byte.byte) : Prop :=
  forall hs store sig fn args hs' result,
    host_application hs store sig fn args hs' result ->
    prefix (stdout hs) (stdout hs').

(* Runtime determinacy is a condition on the reachable configurations.
   Every host interaction must preserve already emitted stdout. *)
Definition command_total (root_m cat_m : module) : Prop :=
  forall stdin stdout exit_code (ready : machine -> Prop) root_inst cat_inst
      adapter_read adapter_write root_read root_write copy start fail,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported cat_m cat_inst "copy" copy ->
    exported cat_m cat_inst "_start" start ->
    (forall q, ready q -> command_linked (snd q) cat_m cat_inst root_read root_write fail) ->
    (forall q, ready q ->
      cat_linked root_m cat_m root_inst cat_inst adapter_read adapter_write root_read root_write q) ->
    (forall q, ready q -> exists event next, ready next /\
      read_call stdin stdout adapter_read q event next) ->
    (forall q b, ready q -> exists ok next, ready next /\
      write_call stdin stdout adapter_write q b ok next) ->
    (forall q, ready q -> exit_code (fst q) = None) ->
    (forall q, ready q -> exists q', exits_one stdin stdout exit_code fail q q') ->
    host_stdout_append stdout ->
    forall q caller, ready q ->
      let initial := (fst q, snd q, caller, invocation start []) in
      (forall x y z, reduce_trans initial x ->
        reduce_tuple x y -> reduce_tuple x z -> y = z) ->
      exists outcome q',
        let finish := (fst q', snd q', caller, entry_result outcome) in
        terminal finish /\
        config_stream stdout finish = stdout (fst q) ++ written outcome /\
        prefix (written outcome) (stdin (fst q)) /\
        (match outcome with
         | Copied bytes => bytes = stdin (fst q) /\ stdin (fst q') = [] /\
           exit_code (fst q') = None
         | Failed _ => exit_code (fst q') = Some 1%Z
         end) /\
        forall current, reduce_trans initial current ->
          (exists bytes, config_stream stdout current = stdout (fst q) ++ bytes /\
            prefix bytes (stdin (fst q))) /\
          reduce_trans current finish /\ Acc (fun y x => reduce_tuple x y) current.

(* The adapter is abstracted to its typed host imports at this boundary.
   Instantiate the exact decoded Root and cat modules using WasmCert, then
   link their exports to the byte-stream and exit contracts above. *)
Definition adapter_store (read write count byte fail : host_function) : store_record :=
  let i32 := T_num T_i32 in
  Build_store_record
    [FC_func_host (Tf [] [i32]) read;
     FC_func_host (Tf [i32] [i32]) write;
     FC_func_host (Tf [] [i32]) count;
     FC_func_host (Tf [i32; i32] [i32]) byte;
     FC_func_host (Tf [] []) fail] [] [] [] [] [].

Definition command_instantiates (root_m cat_m : module) : Prop :=
  forall (hs : host_state) read write count byte fail,
    exists root_s command_s root_inst cat_inst root_read root_write copy start,
      instantiate (adapter_store read write count byte fail) root_m
        [EV_func 0%N; EV_func 1%N; EV_func 2%N; EV_func 3%N]
        (root_s, Build_frame [] root_inst, []) /\
      instantiate root_s cat_m [EV_func root_read; EV_func root_write; EV_func 4%N]
        (command_s, Build_frame [] cat_inst, []) /\
      linked command_s root_m root_inst (root_imports 0%N 1%N) /\
      command_linked command_s cat_m cat_inst root_read root_write 4%N /\
      exported root_m root_inst "read_byte" root_read /\
      exported root_m root_inst "write_byte" root_write /\
      exported cat_m cat_inst "copy" copy /\
      exported cat_m cat_inst "_start" start.

End Execution.

(* The accepted statement. root_bytes is the assembled targets/root/root.wat
   and cat_bytes is the submitted cat.wasm, embedded by the replay
   environment. The proof is checked against this type exactly:

     Theorem artifact_accepted : CatContract.accepted root_bytes cat_bytes. *)
Definition accepted (root_bytes cat_bytes : list Byte.byte) : Prop :=
  exists root_m cat_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module cat_bytes = Some cat_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @cat_linkable hfc memory root_m cat_m /\
      @copies_traces hfc memory runtime root_m cat_m /\
      @copies_stdin hfc memory runtime root_m cat_m.

(* The adapter remains trusted. Its byte sequence is included in the release
   checker, and its behavior is represented by the I/O and exit hypotheses. *)
Definition command_accepted (root_bytes cat_bytes adapter_bytes : list Byte.byte) : Prop :=
  accepted root_bytes cat_bytes /\ all_responses /\
  exists root_m cat_m adapter_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module cat_bytes = Some cat_m /\
    run_parse_module adapter_bytes = Some adapter_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      (forall stdin stdout adapter_read adapter_write,
        @trace_dialogues hfc memory runtime stdin stdout adapter_read adapter_write) /\
      @command_instantiates hfc memory runtime root_m cat_m /\
      @command_traces hfc memory runtime root_m cat_m /\
      @command_total hfc memory runtime root_m cat_m.
