From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* Milestone 1: write every operand to stdout, separated by one space, and
   end the line with LF. This file is the whole statement a proof is
   accepted against. Every name it mentions is defined here or in
   RootContract, so a submission supplies only the artifact bytes and a proof
   of `accepted`. *)

(** * Specification *)

(* Join operands with one ASCII space. Empty operands are kept: two empty
   operands join to a single space, and an operand's own spaces are part of
   it. *)
Fixpoint join_operands (operands : list (list Byte.byte)) : list Byte.byte :=
  match operands with
  | [] => []
  | first :: rest =>
      first ++ match rest with
              | [] => []
              | _ => Byte.x20 :: join_operands rest
              end
  end.

(* The bytes `echo` writes: the joined operands and a final LF. *)
Definition echo_output (operands : list (list Byte.byte)) : list Byte.byte :=
  join_operands operands ++ [Byte.x0a].

Example no_operands : echo_output [] = [Byte.x0a].
Proof. reflexivity. Qed.

Example one_empty_operand : echo_output [[]] = [Byte.x0a].
Proof. reflexivity. Qed.

Example two_empty_operands : echo_output [[]; []] = [Byte.x20; Byte.x0a].
Proof. reflexivity. Qed.

Example one_operand :
  echo_output [[Byte.x61; Byte.x62]] = [Byte.x61; Byte.x62; Byte.x0a].
Proof. reflexivity. Qed.

Example space_inside_an_operand :
  echo_output [[Byte.x61; Byte.x20; Byte.x62]] =
  [Byte.x61; Byte.x20; Byte.x62; Byte.x0a].
Proof. reflexivity. Qed.

Example operands_are_separated_by_one_space :
  echo_output [[Byte.x61]; [Byte.x62]] = [Byte.x61; Byte.x20; Byte.x62; Byte.x0a].
Proof. reflexivity. Qed.

(* echo's imports: root.arg_count, root.arg_byte and root.write_byte are
   root's exports. Any other import, such as root_host.fail for the command
   shim, is linked to an arbitrary address, so `echo` must not depend on
   them. *)
Definition echo_imports (root_count root_byte root_write : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root" ->
  (import_name = byte_name "arg_count" -> address = root_count) /\
  (import_name = byte_name "arg_byte" -> address = root_byte) /\
  (import_name = byte_name "write_byte" -> address = root_write).

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition machine := (host_state * store_record)%type.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).
Definition byte_value (b : Byte.byte) : value := i32 (Z.of_N (Byte.to_N b)).

(* One adapter argument-count call, from any frame, returns the number of
   operands and leaves stdout alone. *)
Definition count_call (q : machine) (operands : list (list Byte.byte))
    (stdout : host_state -> list Byte.byte) (adapter_count : funcaddr)
    (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_count [])
                          (fst q', snd q', f,
                           [v_to_e (i32 (Z.of_nat (List.length operands)))])) /\
  stdout (fst q') = stdout (fst q).

(* One adapter argument-byte call, from any frame, returns the byte at
   (index, position), or -1 when the index or the position is out of range,
   and leaves stdout alone. *)
Definition byte_call (q : machine) (operands : list (list Byte.byte))
    (stdout : host_state -> list Byte.byte) (adapter_byte : funcaddr)
    (index position : N) (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f,
                            invocation adapter_byte [word index; word position])
                          (fst q', snd q', f,
                           [v_to_e (i32 (arg_byte_result operands index position))])) /\
  stdout (fst q') = stdout (fst q).

(* One adapter write of byte b, from any frame, succeeds, appends b to
   stdout and leaves the operands alone. Write errors are outside this
   profile. *)
Definition write_call (q : machine) (stdout : host_state -> list Byte.byte)
    (adapter_write : funcaddr) (b : Byte.byte) (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_write [byte_value b])
                          (fst q', snd q', f, [v_to_e (i32 (write_result true))])) /\
  stdout (fst q') = stdout (fst q) ++ [b].

(* The host answers every argument query from a fixed operand list, and
   every write succeeds, from every ready state. The operand list is given
   before the run and never changes: the argument adapters answer from it
   and do not touch stdout. *)
Definition args_host (operands : list (list Byte.byte))
    (stdout : host_state -> list Byte.byte) (ready : machine -> Prop)
    (adapter_count adapter_byte adapter_write : funcaddr) : Prop :=
  (forall q, ready q ->
     exists q', ready q' /\
       count_call q operands stdout adapter_count q') /\
  (forall q index position, ready q ->
     exists q', ready q' /\
       byte_call q operands stdout adapter_byte index position q') /\
  (forall q b, ready q ->
     exists q', ready q' /\
       write_call q stdout adapter_write b q').

(* Both instances are linked in the state's store. *)
Definition echo_linked (root_m echo_m : module) (root_inst echo_inst : moduleinst)
    (adapter_read adapter_write adapter_count adapter_byte
     root_count root_byte root_write : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
  linked (snd q) echo_m echo_inst (echo_imports root_count root_byte root_write).

(* Every trace. For every host that answers argument queries from a fixed
   operand list, and every linking the host preserves, calling echo's `echo`
   export from any frame runs to a final state, returns nothing, and leaves
   stdout with exactly the joined operands and a final LF. *)
Definition echoes_operands (root_m echo_m : module) : Prop :=
  forall (operands : list (list Byte.byte)) (stdout : host_state -> list Byte.byte)
         (ready : machine -> Prop)
         (root_inst echo_inst : moduleinst)
         (adapter_read adapter_write adapter_count adapter_byte
          root_read root_write root_count root_byte entry : funcaddr),
    args_host operands stdout ready adapter_count adapter_byte adapter_write ->
    (forall q, ready q ->
       echo_linked root_m echo_m root_inst echo_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_count root_byte root_write q) ->
    exported root_m root_inst "write_byte" root_write ->
    exported root_m root_inst "arg_count" root_count ->
    exported root_m root_inst "arg_byte" root_byte ->
    exported echo_m echo_inst "echo" entry ->
    forall q f,
      ready q ->
      exists q',
        stdout (fst q') = stdout (fst q) ++ echo_output operands /\
        reduce_trans (fst q, snd q, f, invocation entry []) (fst q', snd q', f, []).

End Execution.

(* The accepted statement. root_bytes is the assembled targets/root/root.wat
   and echo_bytes is the submitted echo.wasm, embedded by the replay
   environment. The proof is checked against this type exactly:

     Theorem artifact_accepted : EchoContract.accepted root_bytes echo_bytes. *)
Definition accepted (root_bytes echo_bytes : list Byte.byte) : Prop :=
  exists root_m echo_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module echo_bytes = Some echo_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @echo_linkable hfc memory root_m echo_m /\
      @echoes_operands hfc memory runtime root_m echo_m.
