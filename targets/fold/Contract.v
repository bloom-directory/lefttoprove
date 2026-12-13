From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* Milestone 1: `fold -b -w N` on LF-terminated stdin lines with no CR or BS,
   through root's byte I/O and argument interfaces, one byte per call. This
   file is the whole statement a proof is accepted against. Every name it
   mentions is defined here or in RootContract, so a submission supplies only
   the artifact bytes and a proof of each milestone's statement, such as
   `bytes`. *)

(** * Specification *)

(* Fold `input` at byte width `width`, starting with `col` non-LF bytes
   already emitted on the current output line.
   - An LF resets `col` to 0 and preserves the original LF, with no extra
     empty piece when a line's length is a multiple of `width`.
   - Any other byte, when `col >= width`, emits a separating LF first, then
     the byte, and sets `col` to 1.
   - Otherwise it emits the byte and increments `col`. *)
Fixpoint fold_from (width col : N) (input : list Byte.byte) : list Byte.byte :=
  match input with
  | [] => []
  | b :: rest =>
      if Byte.eqb b Byte.x0a then
        Byte.x0a :: fold_from width 0%N rest
      else if N.leb width col then
        Byte.x0a :: b :: fold_from width 1%N rest
      else
        b :: fold_from width (N.succ col) rest
  end.

Definition fold_bytes (width : N) (input : list Byte.byte) : list Byte.byte :=
  fold_from width 0%N input.

Example empty_input :
  fold_bytes 1%N [] = [].
Proof. reflexivity. Qed.

Example empty_line :
  fold_bytes 1%N [Byte.x0a] = [Byte.x0a].
Proof. reflexivity. Qed.

Example consecutive_empty_lines :
  fold_bytes 2%N [Byte.x0a; Byte.x0a] = [Byte.x0a; Byte.x0a].
Proof. reflexivity. Qed.

Example width_one :
  fold_bytes 1%N [Byte.x61; Byte.x62; Byte.x0a]
  = [Byte.x61; Byte.x0a; Byte.x62; Byte.x0a].
Proof. reflexivity. Qed.

Example exact_multiple :
  fold_bytes 2%N [Byte.x61; Byte.x62; Byte.x63; Byte.x64; Byte.x0a]
  = [Byte.x61; Byte.x62; Byte.x0a; Byte.x63; Byte.x64; Byte.x0a].
Proof. reflexivity. Qed.

Example non_multiple :
  fold_bytes 2%N [Byte.x61; Byte.x62; Byte.x63; Byte.x64; Byte.x65; Byte.x0a]
  = [Byte.x61; Byte.x62; Byte.x0a; Byte.x63; Byte.x64; Byte.x0a; Byte.x65; Byte.x0a].
Proof. reflexivity. Qed.

Example mixed_lines :
  fold_bytes 3%N
    [Byte.x61; Byte.x62; Byte.x63; Byte.x0a;
     Byte.x64; Byte.x65; Byte.x66; Byte.x67; Byte.x0a;
     Byte.x0a;
     Byte.x68; Byte.x69; Byte.x0a]
  = [Byte.x61; Byte.x62; Byte.x63; Byte.x0a;
     Byte.x64; Byte.x65; Byte.x66; Byte.x0a; Byte.x67; Byte.x0a;
     Byte.x0a;
     Byte.x68; Byte.x69; Byte.x0a].
Proof. reflexivity. Qed.

Example embedded_nul :
  fold_bytes 2%N [Byte.x61; Byte.x00; Byte.x62; Byte.x0a]
  = [Byte.x61; Byte.x00; Byte.x0a; Byte.x62; Byte.x0a].
Proof. reflexivity. Qed.

Example utf8_byte_split :
  fold_bytes 4%N [Byte.x63; Byte.x61; Byte.x66; Byte.xc3; Byte.xa9; Byte.x0a]
  = [Byte.x63; Byte.x61; Byte.x66; Byte.xc3; Byte.x0a; Byte.xa9; Byte.x0a].
Proof. reflexivity. Qed.

(* Input domain on stdin: empty input, or non-empty LF-terminated lines
   containing no carriage return (0x0d) and no backspace (0x08). *)
Fixpoint valid_input (input : list Byte.byte) : bool :=
  match input with
  | [] => true
  | [b] => Byte.eqb b Byte.x0a
  | b :: rest =>
      negb (Byte.eqb b Byte.x0d) && negb (Byte.eqb b Byte.x08) && valid_input rest
  end.

Example valid_empty : valid_input [] = true.
Proof. reflexivity. Qed.

Example valid_lines :
  valid_input [Byte.x61; Byte.x0a; Byte.x0a] = true.
Proof. reflexivity. Qed.

Example rejects_unterminated :
  valid_input [Byte.x61; Byte.x0a; Byte.x62] = false.
Proof. reflexivity. Qed.

Example rejects_cr :
  valid_input [Byte.x61; Byte.x0d; Byte.x0a] = false.
Proof. reflexivity. Qed.

Example rejects_bs :
  valid_input [Byte.x61; Byte.x08; Byte.x0a] = false.
Proof. reflexivity. Qed.

(* The argument grammar. Arguments exclude the program name, as in root. *)
Definition is_digit (value : Byte.byte) : bool :=
  N.leb 48 (Byte.to_N value) && N.leb (Byte.to_N value) 57.

Definition digits (text : list Byte.byte) : bool :=
  match text with
  | [] => false
  | _ => forallb is_digit text
  end.

Definition decimal (text : list Byte.byte) : N :=
  fold_left (fun total value => (total * 10 + (Byte.to_N value - 48))%N) text 0%N.

(* Widths the statement covers: positive integers strictly below 2^31.
   Larger widths are outside this milestone; keeping width < 2^31 ensures
   the byte-column counter fits in signed and unsigned 32-bit Wasm integers
   without overflow. *)
Definition width_bound : N := 2147483648%N.

(* Accepted command line: `-b`, `-w`, and a nonempty ASCII digit string whose
   decimal value is at least 1 and strictly below `width_bound`. Leading zeros
   are allowed. *)
Definition fold_width (args : list (list Byte.byte)) : option N :=
  match args with
  | [[Byte.x2d; Byte.x62]; [Byte.x2d; Byte.x77]; width_arg] =>
      if digits width_arg then
        let w := decimal width_arg in
        if (N.leb 1 w && N.ltb w width_bound)%bool then Some w else None
      else None
  | _ => None
  end.

Example width_leading_zeros :
  fold_width [byte_name "-b"; byte_name "-w"; byte_name "007"] = Some 7%N.
Proof. reflexivity. Qed.

Example width_zero_excluded :
  fold_width [byte_name "-b"; byte_name "-w"; byte_name "0"] = None.
Proof. reflexivity. Qed.

Example width_bound_max :
  fold_width [byte_name "-b"; byte_name "-w"; byte_name "2147483647"] = Some 2147483647%N.
Proof. reflexivity. Qed.

Example width_bound_excluded :
  fold_width [byte_name "-b"; byte_name "-w"; byte_name "2147483648"] = None.
Proof. reflexivity. Qed.

(* root's arg_count answers a count as an i32, and root's arg_byte takes the
   position as an i32, so a command can only see the first 2^32 arguments and
   the first 2^32 bytes of each argument. Stated over Z, like
   `arg_count_result` and `arg_byte_result`, to avoid unary nat blowup. *)
Definition i32_limit : Z := 4294967296%Z.

Definition addressable (args : list (list Byte.byte)) : Prop :=
  Z.lt (Z.of_nat (List.length args)) i32_limit /\
  Forall (fun arg => Z.lt (Z.of_nat (List.length arg)) i32_limit) args.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).
Definition byte_value (b : Byte.byte) : value := i32 (Z.of_N (Byte.to_N b)).

(* fold's imports: root.read_byte, root.write_byte, root.arg_count and
   root.arg_byte are root's exports. Other imports, such as root_host.fail
   for the command shim or root.exit for a later milestone, are linked to
   arbitrary addresses, so `fold` must not depend on them. *)
Definition fold_imports (root_read root_write root_count root_byte : funcaddr)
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
Definition fold_linkable (root_m fold_m : module) : Prop :=
  exists (s : store_record) root_inst fold_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte entry,
    linked s root_m root_inst
      (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
    linked s fold_m fold_inst (fold_imports root_read root_write root_count root_byte) /\
    exported root_m root_inst "read_byte" root_read /\
    exported root_m root_inst "write_byte" root_write /\
    exported root_m root_inst "arg_count" root_count /\
    exported root_m root_inst "arg_byte" root_byte /\
    exported fold_m fold_inst "fold" entry.

Section Host.
(* The host model. stdin and stdout are any views of the host state as byte
   streams, args is any fixed argument list, and the adapter functions are
   any addresses. Read and write failures are outside this milestone. *)
Variables (stdin stdout : host_state -> list Byte.byte) (args : list (list Byte.byte))
          (adapter_read adapter_write adapter_count adapter_byte : funcaddr).

(* One adapter read, called from any frame, returns the next stdin byte and
   consumes it, or returns -1 on empty stdin. It leaves stdout alone. *)
Definition read_call (q q' : machine) : Prop :=
  stdout (fst q') = stdout (fst q) /\
  match stdin (fst q) with
  | [] =>
      stdin (fst q') = [] /\
      forall f, reduce_trans (fst q, snd q, f, invocation adapter_read [])
                             (fst q', snd q', f, [v_to_e (i32 (read_result EndOfInput))])
  | b :: rest =>
      stdin (fst q') = rest /\
      forall f, reduce_trans (fst q, snd q, f, invocation adapter_read [])
                             (fst q', snd q', f, [v_to_e (i32 (read_result (NextByte b)))])
  end.

(* One adapter write of byte b, called from any frame, returns 0, appends b
   to stdout and leaves stdin alone. *)
Definition write_call (q : machine) (b : Byte.byte) (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_write [byte_value b])
                          (fst q', snd q', f, [v_to_e (i32 (write_result true))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) ++ [b].

(* One adapter argument call, called from any frame, answers from args and
   leaves stdin and stdout alone. *)
Definition count_call (q q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_count [])
                          (fst q', snd q', f, [v_to_e (i32 (arg_count_result args))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q).

Definition byte_call (q : machine) (index position : Wasm_int.Int32.int) (q' : machine)
  : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_byte [word index; word position])
                          (fst q', snd q', f,
                           [v_to_e (i32 (arg_byte_result args
                                          (Z.to_N (Wasm_int.Int32.unsigned index))
                                          (Z.to_N (Wasm_int.Int32.unsigned position))))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q).

(* `ready` is any invariant the host keeps between calls. From a ready state
   every call is answered as above and leads to another ready state. *)
Definition host_model (ready : machine -> Prop) : Prop :=
  (forall q, ready q -> exists q', ready q' /\ read_call q q') /\
  (forall q b, ready q -> exists q', ready q' /\ write_call q b q') /\
  (forall q, ready q -> exists q', ready q' /\ count_call q q') /\
  (forall q index position, ready q -> exists q', ready q' /\ byte_call q index position q').

End Host.

(* Both instances are linked in the state's store. *)
Definition fold_linked (root_m fold_m : module) (root_inst fold_inst : moduleinst)
    (adapter_read adapter_write adapter_count adapter_byte
     root_read root_write root_count root_byte : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
  linked (snd q) fold_m fold_inst (fold_imports root_read root_write root_count root_byte).

(* For every host meeting the model, every linking the host keeps, and every
   addressable argument list `-b -w N` with positive bounded width, calling
   fold's `fold` export from any frame and any ready state whose stdin is in
   `valid_input` returns 0, consumes all of stdin, and appends exactly
   `fold_bytes width stdin` to stdout. *)
Definition fold_stdin (root_m fold_m : module) : Prop :=
  forall stdin stdout args (ready : machine -> Prop) root_inst fold_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte entry,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported root_m root_inst "arg_count" root_count ->
    exported root_m root_inst "arg_byte" root_byte ->
    exported fold_m fold_inst "fold" entry ->
    (forall q, ready q ->
       fold_linked root_m fold_m root_inst fold_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte q) ->
    host_model stdin stdout args adapter_read adapter_write adapter_count adapter_byte ready ->
    addressable args ->
    forall q, ready q ->
      forall width, fold_width args = Some width ->
        valid_input (stdin (fst q)) = true ->
        exists q',
          (forall caller,
             reduce_trans (fst q, snd q, caller, invocation entry [])
                          (fst q', snd q', caller, [v_to_e (i32 0)])) /\
          stdin (fst q') = [] /\
          stdout (fst q') = stdout (fst q) ++ fold_bytes width (stdin (fst q)).

End Execution.

(* The accepted statement. root_bytes is the assembled targets/root/root.wat
   and fold_bytes_artifact is the submitted fold.wasm, embedded by the replay
   environment. The proof is checked against this type exactly:

     Theorem bytes_accepted : FoldContract.bytes root_bytes fold_bytes. *)
Definition bytes (root_bytes fold_bytes_artifact : list Byte.byte) : Prop :=
  exists root_m fold_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module fold_bytes_artifact = Some fold_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @fold_linkable hfc memory root_m fold_m /\
      @fold_stdin hfc memory runtime root_m fold_m.

(* fold's headline: the conjunction of its milestones, in the order
   milestones.json lists them. The acceptance check requires this shape, and
   accepts fold once every milestone's theorem is checked. A scope pull
   request adds a milestone by defining its statement above, adding it here
   and registering it in milestones.json. *)
Definition accepted (root_bytes fold_bytes_artifact : list Byte.byte) : Prop :=
  bytes root_bytes fold_bytes_artifact.
