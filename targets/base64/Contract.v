From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* Milestone 1: stdin-only `base64 -w 0` through root's byte I/O and argument
   interfaces, one byte per call. This file is the whole statement a proof is
   accepted against. Every name it mentions is defined here or in
   RootContract, so a submission supplies only the artifact bytes and a proof
   of each milestone's statement, such as `encode`. *)

(** * RFC 4648 Base64 specification *)

Definition base64_alphabet : list Byte.byte :=
  list_byte_of_string
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".

Definition base64_char (index : N) : Byte.byte :=
  nth (N.to_nat index) base64_alphabet Byte.x3d.

Definition pad_byte : Byte.byte := Byte.x3d.

(* Encode raw bytes using the RFC 4648 Base64 alphabet and canonical '='
   padding, with no line wrapping and no trailing LF. *)
Fixpoint encode_bytes (input : list Byte.byte) : list Byte.byte :=
  match input with
  | [] => []
  | [a] =>
      let b0 := Byte.to_N a in
      [base64_char (N.div b0 4);
       base64_char ((N.modulo b0 4) * 16);
       pad_byte;
       pad_byte]
  | [a; b] =>
      let b0 := Byte.to_N a in
      let b1 := Byte.to_N b in
      [base64_char (N.div b0 4);
       base64_char ((N.modulo b0 4) * 16 + N.div b1 16);
       base64_char ((N.modulo b1 16) * 4);
       pad_byte]
  | a :: b :: c :: rest =>
      let b0 := Byte.to_N a in
      let b1 := Byte.to_N b in
      let b2 := Byte.to_N c in
      base64_char (N.div b0 4) ::
      base64_char ((N.modulo b0 4) * 16 + N.div b1 16) ::
      base64_char ((N.modulo b1 16) * 4 + N.div b2 64) ::
      base64_char (N.modulo b2 64) ::
      encode_bytes rest
  end.

Example rfc4648_empty :
  encode_bytes [] = [].
Proof. reflexivity. Qed.

Example rfc4648_f :
  encode_bytes (list_byte_of_string "f") = list_byte_of_string "Zg==".
Proof. reflexivity. Qed.

Example rfc4648_fo :
  encode_bytes (list_byte_of_string "fo") = list_byte_of_string "Zm8=".
Proof. reflexivity. Qed.

Example rfc4648_foo :
  encode_bytes (list_byte_of_string "foo") = list_byte_of_string "Zm9v".
Proof. reflexivity. Qed.

Example rfc4648_foob :
  encode_bytes (list_byte_of_string "foob") = list_byte_of_string "Zm9vYg==".
Proof. reflexivity. Qed.

Example rfc4648_fooba :
  encode_bytes (list_byte_of_string "fooba") = list_byte_of_string "Zm9vYmE=".
Proof. reflexivity. Qed.

Example rfc4648_foobar :
  encode_bytes (list_byte_of_string "foobar") = list_byte_of_string "Zm9vYmFy".
Proof. reflexivity. Qed.

Example binary_plus_slash :
  encode_bytes [Byte.x00; Byte.xff; Byte.x80] = list_byte_of_string "AP+A".
Proof. reflexivity. Qed.

(** * Operand addressability and profile domain *)

(* root's arg_count answers a count as an i32, and root's arg_byte takes the
   position as an i32, so an artifact can only see the first 2^32 operands
   and the first 2^32 bytes of each one. Stated over Z because 2^32 is not
   representable as a tractable unary nat. *)
Definition i32_limit : Z := 4294967296%Z.

Definition addressable (operands : list (list Byte.byte)) : Prop :=
  Z.lt (Z.of_nat (List.length operands)) i32_limit /\
  Forall (fun arg => Z.lt (Z.of_nat (List.length arg)) i32_limit) operands.

(* The base64.encode profile fixes the command-line invocation `base64 -w 0`,
   i.e., operands ["-w"; "0"] without the program name. *)
Definition valid_input (operands : list (list Byte.byte)) : Prop :=
  operands = [byte_name "-w"; byte_name "0"].

Example valid_input_addressable :
  forall operands, valid_input operands -> addressable operands.
Proof.
  intros operands ->.
  unfold addressable, i32_limit, Z.lt.
  split; [reflexivity | repeat constructor; reflexivity].
Qed.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).
Definition byte_value (b : Byte.byte) : value := i32 (Z.of_N (Byte.to_N b)).

(* base64's imports: root.read_byte, root.write_byte, root.arg_count and
   root.arg_byte are root's exports. Other imports, such as root_host.fail
   for the command shim, are linked to arbitrary addresses, so `encode` must
   not depend on them. *)
Definition base64_imports (root_read root_write root_count root_byte : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root" ->
  (import_name = byte_name "read_byte" -> address = root_read) /\
  (import_name = byte_name "write_byte" -> address = root_write) /\
  (import_name = byte_name "arg_count" -> address = root_count) /\
  (import_name = byte_name "arg_byte" -> address = root_byte).

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition machine := (host_state * store_record)%type.

(* Non-vacuity: some store and instances satisfy every linking hypothesis of
   the statement at once. *)
Definition encode_linkable (root_m base64_m : module) : Prop :=
  exists (s : store_record) root_inst base64_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte entry,
    linked s root_m root_inst
      (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
    linked s base64_m base64_inst
      (base64_imports root_read root_write root_count root_byte) /\
    exported root_m root_inst "read_byte" root_read /\
    exported root_m root_inst "write_byte" root_write /\
    exported root_m root_inst "arg_count" root_count /\
    exported root_m root_inst "arg_byte" root_byte /\
    exported base64_m base64_inst "encode" entry.

Section Host.
(* The host model. stdin and stdout are any views of the host state as byte
   streams, operands is any fixed operand list, read_fails and write_fails
   indicate whether the next read or write fails, and the adapter functions
   are any addresses. *)
Variables (stdin stdout : host_state -> list Byte.byte)
          (operands : list (list Byte.byte))
          (read_fails write_fails : host_state -> bool)
          (adapter_read adapter_write adapter_count adapter_byte : funcaddr).

(* One adapter read, called from any frame, returns the encoded event and
   leaves stdout alone. A byte is taken from the front of stdin; end of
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

(* One adapter argument-count call, called from any frame, answers from
   operands and leaves stdin, stdout, and error flags alone. *)
Definition count_call (q q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_count [])
                          (fst q', snd q', f, [v_to_e (i32 (arg_count_result operands))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) /\
  read_fails (fst q') = read_fails (fst q) /\
  write_fails (fst q') = write_fails (fst q).

(* One adapter argument-byte call, called from any frame, answers the byte at
   (index, position) from operands, or -1 out of range, and leaves stdin,
   stdout, and error flags alone. *)
Definition byte_call (q : machine) (index position : Wasm_int.Int32.int) (q' : machine)
  : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_byte [word index; word position])
                          (fst q', snd q', f,
                           [v_to_e (i32 (arg_byte_result operands
                                          (Z.to_N (Wasm_int.Int32.unsigned index))
                                          (Z.to_N (Wasm_int.Int32.unsigned position))))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) /\
  read_fails (fst q') = read_fails (fst q) /\
  write_fails (fst q') = write_fails (fst q).

(* `ready` is any invariant the host keeps between calls. From a ready state
   every call is answered as above and leads to another ready state. *)
Definition host_model (ready : machine -> Prop) : Prop :=
  (forall q, ready q ->
     exists q', ready q' /\
       read_call q (if read_fails (fst q) then ReadError
                    else match stdin (fst q) with
                         | [] => EndOfInput
                         | b :: _ => NextByte b
                         end) q') /\
  (forall q b, ready q ->
     exists q', ready q' /\ write_call q b (negb (write_fails (fst q))) q') /\
  (forall q, ready q -> exists q', ready q' /\ count_call q q') /\
  (forall q index position, ready q ->
     exists q', ready q' /\ byte_call q index position q').

End Host.

(* Both instances are linked in the state's store. *)
Definition base64_linked (root_m base64_m : module) (root_inst base64_inst : moduleinst)
    (adapter_read adapter_write adapter_count adapter_byte
     root_read root_write root_count root_byte : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
  linked (snd q) base64_m base64_inst
    (base64_imports root_read root_write root_count root_byte).

(* For every host meeting the model, every linking the host keeps, and
   `valid_input operands` (`-w 0`), calling base64's `encode` export from
   any frame and any ready state:
   - returns `command_status failed` (`0` on full write, `1` on read/write
     error), where `false` means stdin is exhausted and stdout gained all of
     `encode_bytes (stdin (fst q))`, and `true` means stdout gained a prefix
     of `encode_bytes (stdin (fst q))`;
   - when no read or write fails in any ready state, returns 0, empties
     stdin, and appends `encode_bytes (stdin (fst q))` to stdout;
   - when `read_fails (fst q)` holds initially, returns 1 and leaves stdin
     and stdout unchanged. *)
Definition base64_stdin (root_m base64_m : module) : Prop :=
  forall stdin stdout operands read_fails write_fails (ready : machine -> Prop)
         root_inst base64_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte entry,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported root_m root_inst "arg_count" root_count ->
    exported root_m root_inst "arg_byte" root_byte ->
    exported base64_m base64_inst "encode" entry ->
    (forall q, ready q ->
       base64_linked root_m base64_m root_inst base64_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte q) ->
    host_model stdin stdout operands read_fails write_fails
      adapter_read adapter_write adapter_count adapter_byte ready ->
    valid_input operands ->
    forall q, ready q ->
      (exists q' (failed : bool),
         (forall caller,
            reduce_trans (fst q, snd q, caller, invocation entry [])
                         (fst q', snd q', caller, [v_to_e (i32 (command_status failed))])) /\
         if failed then
           exists written rest,
             stdout (fst q') = stdout (fst q) ++ written /\
             written ++ rest = encode_bytes (stdin (fst q))
         else
           stdin (fst q') = [] /\
           stdout (fst q') = stdout (fst q) ++ encode_bytes (stdin (fst q))) /\
      ((forall s, ready s -> read_fails (fst s) = false /\ write_fails (fst s) = false) ->
       exists q',
         (forall caller,
            reduce_trans (fst q, snd q, caller, invocation entry [])
                         (fst q', snd q', caller, [v_to_e (i32 0)])) /\
         stdin (fst q') = [] /\
         stdout (fst q') = stdout (fst q) ++ encode_bytes (stdin (fst q))) /\
      (read_fails (fst q) = true ->
       exists q',
         (forall caller,
            reduce_trans (fst q, snd q, caller, invocation entry [])
                         (fst q', snd q', caller, [v_to_e (i32 1)])) /\
         stdin (fst q') = stdin (fst q) /\
         stdout (fst q') = stdout (fst q)).

End Execution.

(* The accepted statement. root_bytes is the assembled targets/root/root.wat
   and base64_bytes is the submitted base64.wasm, embedded by the replay
   environment. The proof is checked against this type exactly:

     Theorem encode_accepted : Base64Contract.encode root_bytes base64_bytes. *)
Definition encode (root_bytes base64_bytes : list Byte.byte) : Prop :=
  exists root_m base64_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module base64_bytes = Some base64_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @encode_linkable hfc memory root_m base64_m /\
      @base64_stdin hfc memory runtime root_m base64_m.

(* base64's headline: the conjunction of its milestones, in the order
   milestones.json lists them. The acceptance check requires this shape, and
   accepts base64 once every milestone's theorem is checked. A scope pull
   request adds a milestone by defining its statement above, adding it here
   and registering it in milestones.json. Proved milestones stay checked. *)
Definition accepted (root_bytes base64_bytes : list Byte.byte) : Prop :=
  encode root_bytes base64_bytes.
