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

(* root's arg_count answers a count as an i32, and root's arg_byte takes the
   position as an i32, so an artifact can only see the first 2^32 operands
   and the first 2^32 bytes of each one. The statement covers only operand
   lists inside that range. The bound is stated over Z, like `arg_count_result`
   and `arg_byte_result`, because 2^32 is not representable as a unary nat:
   a nat bound would be a four-billion-cell term that no tactic can
   evaluate. *)
Definition i32_limit : Z := 4294967296%Z.

Definition addressable (operands : list (list Byte.byte)) : Prop :=
  Z.lt (Z.of_nat (List.length operands)) i32_limit /\
  Forall (fun arg => Z.lt (Z.of_nat (List.length arg)) i32_limit) operands.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).
Definition byte_value (b : Byte.byte) : value := i32 (Z.of_N (Byte.to_N b)).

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

(* Non-vacuity: some store and instances satisfy every linking hypothesis of
   the statement at once. *)
Definition echo_linkable (root_m echo_m : module) : Prop :=
  exists (s : store_record) root_inst echo_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_count root_byte root_write entry,
    linked s root_m root_inst
      (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
    linked s echo_m echo_inst (echo_imports root_count root_byte root_write) /\
    exported root_m root_inst "arg_count" root_count /\
    exported root_m root_inst "arg_byte" root_byte /\
    exported root_m root_inst "write_byte" root_write /\
    exported echo_m echo_inst "echo" entry.

Section Host.
(* The host model. stdout is any view of the host state as a byte stream,
   operands is any fixed operand list, and the adapter functions are any
   addresses. *)
Variables (stdout : host_state -> list Byte.byte) (operands : list (list Byte.byte))
          (adapter_count adapter_byte adapter_write : funcaddr).

(* One adapter argument-count call, called from any frame, answers the number
   of operands and leaves stdout alone. *)
Definition count_call (q q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_count [])
                          (fst q', snd q', f, [v_to_e (i32 (arg_count_result operands))])) /\
  stdout (fst q') = stdout (fst q).

(* One adapter argument-byte call, called from any frame, answers the byte at
   (index, position), both read as unsigned, or -1 when the index or the
   position is out of range, and leaves stdout alone. *)
Definition byte_call (q : machine) (index position : Wasm_int.Int32.int) (q' : machine)
  : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_byte [word index; word position])
                          (fst q', snd q', f,
                           [v_to_e (i32 (arg_byte_result operands
                                          (Z.to_N (Wasm_int.Int32.unsigned index))
                                          (Z.to_N (Wasm_int.Int32.unsigned position))))])) /\
  stdout (fst q') = stdout (fst q).

(* One adapter write of byte b, called from any frame, returns 0, appends b to
   stdout and leaves the operands alone. Write errors are outside this
   profile. *)
Definition write_call (q : machine) (b : Byte.byte) (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_write [byte_value b])
                          (fst q', snd q', f, [v_to_e (i32 (write_result true))])) /\
  stdout (fst q') = stdout (fst q) ++ [b].

(* `ready` is any invariant the host keeps between calls. From a ready state
   every call is answered as above and leads to another ready state. *)
Definition host_model (ready : machine -> Prop) : Prop :=
  (forall q, ready q -> exists q', ready q' /\ count_call q q') /\
  (forall q index position, ready q ->
     exists q', ready q' /\ byte_call q index position q') /\
  (forall q b, ready q -> exists q', ready q' /\ write_call q b q').

End Host.

(* Both instances are linked in the state's store. *)
Definition echo_linked (root_m echo_m : module) (root_inst echo_inst : moduleinst)
    (adapter_read adapter_write adapter_count adapter_byte
     root_count root_byte root_write : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
  linked (snd q) echo_m echo_inst (echo_imports root_count root_byte root_write).

(* For every host meeting the model, and every linking the host keeps, and
   every operand list the artifact can address, calling echo's `echo` export
   from any frame and any ready state runs to a final state, returns nothing,
   and leaves stdout with exactly the joined operands and a final LF. *)
Definition echo_operands (root_m echo_m : module) : Prop :=
  forall stdout operands (ready : machine -> Prop) root_inst echo_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_count root_byte root_write entry,
    exported root_m root_inst "arg_count" root_count ->
    exported root_m root_inst "arg_byte" root_byte ->
    exported root_m root_inst "write_byte" root_write ->
    exported echo_m echo_inst "echo" entry ->
    (forall q, ready q ->
       echo_linked root_m echo_m root_inst echo_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_count root_byte root_write q) ->
    host_model stdout operands adapter_count adapter_byte adapter_write ready ->
    addressable operands ->
    forall q f,
      ready q ->
      exists q',
        stdout (fst q') = stdout (fst q) ++ echo_output operands /\
        reduce_trans (fst q, snd q, f, invocation entry []) (fst q', snd q', f, []).

End Execution.

(* The milestone's statement. root_bytes is the assembled
   targets/root/root.wat and echo_bytes is the submitted echo.wasm, embedded
   by the replay environment. The proof is checked against this type
   exactly:

     Theorem join_accepted : EchoContract.join root_bytes echo_bytes. *)
Definition join (root_bytes echo_bytes : list Byte.byte) : Prop :=
  exists root_m echo_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module echo_bytes = Some echo_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @echo_linkable hfc memory root_m echo_m /\
      @echo_operands hfc memory runtime root_m echo_m.

(* The headline: the conjunction of the milestones, in the order
   milestones.json lists them. The acceptance check requires this shape, and
   accepts echo once every milestone's theorem is checked. A scope pull
   request adds a milestone by defining its statement above, adding it here
   and registering it in milestones.json. Proved milestones stay checked. *)
Definition accepted (root_bytes echo_bytes : list Byte.byte) : Prop :=
  join root_bytes echo_bytes.
