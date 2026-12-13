From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* Milestone 1: evaluate `test -n STRING` and `test -z STRING` through root's
   argument interface, one byte per call, returning 0 when the predicate
   holds and 1 otherwise without writing to stdout or stderr. This file is
   the whole statement a proof is accepted against. Every name it mentions is
   defined here or in RootContract, so a submission supplies only the
   artifact bytes and a proof of `strings`. *)

(** * Specification *)

Definition op_n : list Byte.byte := byte_name "-n".
Definition op_z : list Byte.byte := byte_name "-z".

Fixpoint bytes_eqb (a b : list Byte.byte) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => if Byte.eqb x y then bytes_eqb xs ys else false
  | _, _ => false
  end.

(* Evaluate the unary string predicate `-n` (non-empty) or `-z` (empty) on a
   two-operand input `[op; s]`. Returns true when the predicate holds. *)
Definition eval_predicate (operands : list (list Byte.byte)) : bool :=
  match operands with
  | [op; s] =>
      if bytes_eqb op op_n then
        match s with [] => false | _ :: _ => true end
      else if bytes_eqb op op_z then
        match s with [] => true | _ :: _ => false end
      else false
  | _ => false
  end.

(* Exit status: 0 when the chosen predicate holds, 1 otherwise. *)
Definition expected_status (operands : list (list Byte.byte)) : Z :=
  command_status (negb (eval_predicate operands)).

Example n_empty : expected_status [op_n; []] = 1%Z.
Proof. reflexivity. Qed.

Example n_nonempty : expected_status [op_n; [Byte.x61]] = 0%Z.
Proof. reflexivity. Qed.

Example z_empty : expected_status [op_z; []] = 0%Z.
Proof. reflexivity. Qed.

Example z_nonempty : expected_status [op_z; [Byte.x61]] = 1%Z.
Proof. reflexivity. Qed.

Example n_operator_operand : expected_status [op_n; op_z] = 0%Z.
Proof. reflexivity. Qed.

Example z_operator_operand : expected_status [op_z; op_n] = 1%Z.
Proof. reflexivity. Qed.

(* root's arg_count answers a count as an i32, and root's arg_byte takes the
   position as an i32, so an artifact can only see the first 2^32 operands
   and the first 2^32 bytes of each one. The bound is stated over Z, like
   `arg_count_result` and `arg_byte_result`, because 2^32 is not
   representable as a unary nat: a nat bound would be a four-billion-cell
   term that no tactic can evaluate. *)
Definition i32_limit : Z := 4294967296%Z.

Definition addressable (operands : list (list Byte.byte)) : Prop :=
  Z.lt (Z.of_nat (List.length operands)) i32_limit /\
  Forall (fun arg => Z.lt (Z.of_nat (List.length arg)) i32_limit) operands.

(* Input domain: exactly two operands `[op; s]`, where `op` is `-n` or `-z`,
   `s` contains no NUL byte, and the operand list fits root's i32 ABI. *)
Definition valid_input (operands : list (list Byte.byte)) : Prop :=
  exists op s,
    operands = [op; s] /\
    (op = op_n \/ op = op_z) /\
    ~ In Byte.x00 s /\
    addressable operands.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).

(* test's imports: root.arg_count and root.arg_byte are root's exports. Any
   other import, such as root.write_byte, root.read_byte, root.exit, or
   root_host.fail for the command shim, is linked to an arbitrary address,
   so `test` must not call or depend on them. *)
Definition test_imports (root_count root_byte : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root" ->
  (import_name = byte_name "arg_count" -> address = root_count) /\
  (import_name = byte_name "arg_byte" -> address = root_byte).

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition machine := (host_state * store_record)%type.

(* Non-vacuity: some store and instances satisfy every linking hypothesis of
   the statement at once. *)
Definition test_linkable (root_m test_m : module) : Prop :=
  exists (s : store_record) root_inst test_inst
         adapter_count adapter_byte root_count root_byte entry,
    linked s root_m root_inst (root_arg_imports adapter_count adapter_byte) /\
    linked s test_m test_inst (test_imports root_count root_byte) /\
    exported root_m root_inst "arg_count" root_count /\
    exported root_m root_inst "arg_byte" root_byte /\
    exported test_m test_inst "test" entry.

Section Host.
(* The host model. stdout and stderr are any views of the host state as
   byte streams, operands is any fixed operand list, and the adapter
   functions are any addresses. *)
Variables (stdout stderr : host_state -> list Byte.byte)
          (operands : list (list Byte.byte))
          (adapter_count adapter_byte : funcaddr).

(* One adapter argument-count call, called from any frame, answers the number
   of operands and leaves stdout and stderr alone. *)
Definition count_call (q q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_count [])
                          (fst q', snd q', f, [v_to_e (i32 (arg_count_result operands))])) /\
  stdout (fst q') = stdout (fst q) /\
  stderr (fst q') = stderr (fst q).

(* One adapter argument-byte call, called from any frame, answers the byte at
   (index, position), both read as unsigned, or -1 when the index or the
   position is out of range, and leaves stdout and stderr alone. *)
Definition byte_call (q : machine) (index position : Wasm_int.Int32.int) (q' : machine)
  : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_byte [word index; word position])
                          (fst q', snd q', f,
                           [v_to_e (i32 (arg_byte_result operands
                                          (Z.to_N (Wasm_int.Int32.unsigned index))
                                          (Z.to_N (Wasm_int.Int32.unsigned position))))])) /\
  stdout (fst q') = stdout (fst q) /\
  stderr (fst q') = stderr (fst q).

(* `ready` is any invariant the host keeps between calls. From a ready state
   every argument call is answered as above and leads to another ready
   state. *)
Definition host_model (ready : machine -> Prop) : Prop :=
  (forall q, ready q -> exists q', ready q' /\ count_call q q') /\
  (forall q index position, ready q ->
     exists q', ready q' /\ byte_call q index position q').

End Host.

(* Both instances are linked in the state's store. *)
Definition test_linked (root_m test_m : module) (root_inst test_inst : moduleinst)
    (adapter_count adapter_byte root_count root_byte : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst (root_arg_imports adapter_count adapter_byte) /\
  linked (snd q) test_m test_inst (test_imports root_count root_byte).

(* For every host meeting the model, every linking the host keeps, and every
   operand list in `valid_input`, calling test's `test` export from any
   ready state and any caller frame runs to a final state, returns
   `expected_status operands` (0 or 1), and leaves stdout and stderr
   unchanged. *)
Definition test_evaluates (root_m test_m : module) : Prop :=
  forall stdout stderr operands (ready : machine -> Prop) root_inst test_inst
         adapter_count adapter_byte root_count root_byte entry,
    exported root_m root_inst "arg_count" root_count ->
    exported root_m root_inst "arg_byte" root_byte ->
    exported test_m test_inst "test" entry ->
    (forall q, ready q ->
       test_linked root_m test_m root_inst test_inst
         adapter_count adapter_byte root_count root_byte q) ->
    host_model stdout stderr operands adapter_count adapter_byte ready ->
    valid_input operands ->
    forall q,
      ready q ->
      exists q',
        (forall caller,
           reduce_trans (fst q, snd q, caller, invocation entry [])
                        (fst q', snd q', caller, [v_to_e (i32 (expected_status operands))])) /\
        stdout (fst q') = stdout (fst q) /\
        stderr (fst q') = stderr (fst q).

End Execution.

(* The milestone's statement. root_bytes is the assembled
   targets/root/root.wat and test_bytes is the submitted test.wasm, embedded
   by the replay environment. The proof is checked against this type
   exactly:

     Theorem strings_accepted : TestContract.strings root_bytes test_bytes. *)
Definition strings (root_bytes test_bytes : list Byte.byte) : Prop :=
  exists root_m test_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module test_bytes = Some test_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @test_linkable hfc memory root_m test_m /\
      @test_evaluates hfc memory runtime root_m test_m.

(* The headline: the conjunction of the milestones, in the order
   milestones.json lists them. The acceptance check requires this shape, and
   accepts test once every milestone's theorem is checked. A scope pull
   request adds a milestone by defining its statement above, adding it here
   and registering it in milestones.json. Proved milestones stay checked. *)
Definition accepted (root_bytes test_bytes : list Byte.byte) : Prop :=
  strings root_bytes test_bytes.
