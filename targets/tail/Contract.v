From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* `tail -n N` on stdin, through root's byte I/O and argument interfaces,
   one byte per call. This file is the whole statement a proof is accepted
   against. Every name it mentions is defined here or in RootContract, so a
   submission supplies only the artifact bytes and a proof of each
   milestone's statement, such as `lines`. *)

(* The input as lines. Each line keeps its LF. A final run of bytes without
   an LF is a last, unterminated line; the statements below cover only
   input that ends in an LF, or is empty. *)
Fixpoint split_lines (current input : list Byte.byte) {struct input}
  : list (list Byte.byte) :=
  match input with
  | [] =>
      match current with
      | [] => []
      | _ => [rev current]
      end
  | value :: rest =>
      if Byte.eqb value Byte.x0a
      then rev (value :: current) :: split_lines [] rest
      else split_lines (value :: current) rest
  end.

Definition input_lines (input : list Byte.byte) : list (list Byte.byte) :=
  split_lines [] input.

(* The last `count` items of a list, or all of them if it has fewer. *)
Definition last_items {A : Type} (count : nat) (items : list A) : list A :=
  skipn (List.length items - count) items.

(* The bytes of the final `count` lines, or all of the input if it has
   fewer lines, in input order. *)
Definition line_suffix (count : nat) (input : list Byte.byte) : list Byte.byte :=
  List.concat (last_items count (input_lines input)).

(* Input made of complete lines: empty, or ending in an LF. *)
Definition terminated (input : list Byte.byte) : Prop :=
  input = [] \/ exists init, input = init ++ [Byte.x0a].

Example two_of_three :
  line_suffix 2 [Byte.x61; Byte.x0a; Byte.x62; Byte.x0a; Byte.x63; Byte.x0a]
  = [Byte.x62; Byte.x0a; Byte.x63; Byte.x0a].
Proof. reflexivity. Qed.

Example zero_lines : line_suffix 0 [Byte.x61; Byte.x0a] = [].
Proof. reflexivity. Qed.

Example more_than_present :
  line_suffix 5 [Byte.x61; Byte.x0a; Byte.x62; Byte.x0a]
  = [Byte.x61; Byte.x0a; Byte.x62; Byte.x0a].
Proof. reflexivity. Qed.

Example empty_lines :
  line_suffix 2 [Byte.x61; Byte.x0a; Byte.x0a; Byte.x0a] = [Byte.x0a; Byte.x0a].
Proof. reflexivity. Qed.

Example empty_input : line_suffix 3 [] = [].
Proof. reflexivity. Qed.

(* The documented buffer limit. The statement covers inputs whose final
   lines, the bytes tail must emit, total at most this many bytes. An
   artifact may keep a larger buffer; how it handles a longer suffix is
   resource exhaustion, outside this profile. *)
Definition buffer_limit : nat := 4095.

(* The argument grammar, as for head. Arguments exclude the program name,
   as in root. *)
Definition is_digit (value : Byte.byte) : bool :=
  N.leb 48 (Byte.to_N value) && N.leb (Byte.to_N value) 57.

Definition digits (text : list Byte.byte) : bool :=
  match text with
  | [] => false
  | _ => forallb is_digit text
  end.

Definition decimal (text : list Byte.byte) : nat :=
  fold_left (fun total value => total * 10 + (N.to_nat (Byte.to_N value) - 48)) text 0.

(* The line count. With no arguments it is 10, as in GNU tail. With the two
   arguments `-n` and a nonempty string of ASCII digits it is that decimal
   number; leading zeros are allowed. Any other argument list, including
   `-n +N`, `-n -N` and `-nN`, is outside the accepted grammar. *)
Definition line_count (args : list (list Byte.byte)) : option nat :=
  match args with
  | [] => Some 10
  | [[Byte.x2d; Byte.x6e]; count] => if digits count then Some (decimal count) else None
  | _ => None
  end.

Example leading_zeros :
  line_count [[Byte.x2d; Byte.x6e]; [Byte.x30; Byte.x30; Byte.x37]] = Some 7.
Proof. reflexivity. Qed.

Example no_arguments : line_count [] = Some 10.
Proof. reflexivity. Qed.

(* root's arg_byte takes the position as an i32, so the statement covers
   only arguments shorter than 2^32 bytes. *)
Definition addressable (args : list (list Byte.byte)) : Prop :=
  Forall (fun arg => List.length arg < Nat.pow 2 32) args.

(* Counts the statement covers. GNU tail accepts larger counts. *)
Definition bound : nat := Nat.pow 2 31.

(* Bytes that can start a count GNU tail accepts: a digit, a sign, C-locale
   white space, or one of GNU's size suffixes. *)
Definition suffix (value : Byte.byte) : bool :=
  existsb (Byte.eqb value) (String.list_byte_of_string "bkKmMGTPEZYRQ").

Definition space (value : Byte.byte) : bool :=
  existsb (Byte.eqb value) [Byte.x20; Byte.x09; Byte.x0a; Byte.x0b; Byte.x0c; Byte.x0d].

Definition count_start (value : Byte.byte) : bool :=
  is_digit value || Byte.eqb value Byte.x2b || Byte.eqb value Byte.x2d ||
  space value || suffix value.

(* Argument lists that GNU tail rejects with exit status 1: `-n` with no
   count, an empty count, a count that can't start a number, and digits
   followed by a byte that is neither a digit nor a size suffix. *)
Inductive usage_error : list (list Byte.byte) -> Prop :=
| missing_count : usage_error [[Byte.x2d; Byte.x6e]]
| empty_count : usage_error [[Byte.x2d; Byte.x6e]; []]
| bad_start value rest :
    count_start value = false ->
    usage_error [[Byte.x2d; Byte.x6e]; value :: rest]
| bad_suffix number value rest :
    digits number = true -> is_digit value = false -> suffix value = false ->
    usage_error [[Byte.x2d; Byte.x6e]; number ++ value :: rest].

Example letter_count :
  usage_error [[Byte.x2d; Byte.x6e]; [Byte.x78]].
Proof. apply bad_start. reflexivity. Qed.

Example digit_then_letter :
  usage_error [[Byte.x2d; Byte.x6e]; [Byte.x35; Byte.x78]].
Proof. apply (bad_suffix [Byte.x35] Byte.x78 []); reflexivity. Qed.

(* Milestone tail.window: dropping complete old lines from the front of the
   input cannot change the final `count` lines, as long as at least `count`
   lines remain. This is what lets a rolling buffer forget old input. It is
   a statement about the specification alone, so it holds for any artifact
   bytes. *)
Definition drops_old_lines : Prop :=
  forall count old recent,
    terminated old ->
    count <= List.length (input_lines recent) ->
    line_suffix count (old ++ recent) = line_suffix count recent.

Definition window (root_bytes tail_bytes : list Byte.byte) : Prop :=
  drops_old_lines.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).
Definition byte_value (b : Byte.byte) : value := i32 (Z.of_N (Byte.to_N b)).

(* tail's imports: root.read_byte, root.write_byte, root.arg_count and
   root.arg_byte are root's exports. Other imports are linked to arbitrary
   addresses, so `tail` must not depend on them. *)
Definition tail_imports (root_read root_write root_count root_byte : funcaddr)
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

(* tail keeps its buffer in memories it defines itself. `linked` requires
   every import to be a function, so the instance's memories are the
   module's own, in order. Each is at least as large as the minimum the
   module declares, as instantiation makes it. Tables and globals are left
   unconstrained. *)
Definition owns_memories (s : store_record) (m : module) (inst : moduleinst) : Prop :=
  Forall2 (fun mem address =>
    exists inst_mem,
      lookup_N (s_mems s) address = Some inst_mem /\
      N.le (N.mul page_size (lim_min (modmem_type mem))) (operations.mem_length inst_mem))
    (mod_mems m) (inst_mems inst).

(* A host call leaves the memories at these addresses alone. *)
Definition keeps (private : list memaddr) (q q' : machine) : Prop :=
  forall address, In address private ->
    lookup_N (s_mems (snd q')) address = lookup_N (s_mems (snd q)) address.

(* s' differs from s at most in the contents of the memories at these
   addresses. Each of them keeps its type and length. *)
Definition rewrites (private : list memaddr) (s s' : store_record) : Prop :=
  s_funcs s' = s_funcs s /\ s_tables s' = s_tables s /\
  s_globals s' = s_globals s /\ s_elems s' = s_elems s /\ s_datas s' = s_datas s /\
  List.length (s_mems s') = List.length (s_mems s) /\
  forall address,
    (~ In address private ->
       lookup_N (s_mems s') address = lookup_N (s_mems s) address) /\
    (In address private ->
       forall inst_mem, lookup_N (s_mems s) address = Some inst_mem ->
       exists inst_mem',
         lookup_N (s_mems s') address = Some inst_mem' /\
         meminst_type inst_mem' = meminst_type inst_mem /\
         operations.mem_length inst_mem' = operations.mem_length inst_mem).

(* Non-vacuity: some store and instances satisfy every linking hypothesis of
   the statement at once. *)
Definition tail_linkable (root_m tail_m : module) : Prop :=
  exists (s : store_record) root_inst tail_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte entry,
    linked s root_m root_inst
      (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
    linked s tail_m tail_inst (tail_imports root_read root_write root_count root_byte) /\
    owns_memories s tail_m tail_inst /\
    exported root_m root_inst "read_byte" root_read /\
    exported root_m root_inst "write_byte" root_write /\
    exported root_m root_inst "arg_count" root_count /\
    exported root_m root_inst "arg_byte" root_byte /\
    exported tail_m tail_inst "tail" entry.

Section Host.
(* The host model. stdin and stdout are any views of the host state as byte
   streams, args is any fixed argument list, the adapter functions are any
   addresses, and `private` is the list of tail's memory addresses. *)
Variables (stdin stdout : host_state -> list Byte.byte) (args : list (list Byte.byte))
          (adapter_read adapter_write adapter_count adapter_byte : funcaddr)
          (private : list memaddr).

(* One adapter read, called from any frame, returns the next stdin byte and
   consumes it, or returns -1 on empty stdin. It leaves stdout and tail's
   memories alone. *)
Definition read_call (q q' : machine) : Prop :=
  stdout (fst q') = stdout (fst q) /\ keeps private q q' /\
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
   to stdout and leaves stdin and tail's memories alone. *)
Definition write_call (q : machine) (b : Byte.byte) (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_write [byte_value b])
                          (fst q', snd q', f, [v_to_e (i32 (write_result true))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) ++ [b] /\
  keeps private q q'.

(* One adapter argument call, called from any frame, answers from args and
   leaves stdin, stdout and tail's memories alone. *)
Definition count_call (q q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_count [])
                          (fst q', snd q', f, [v_to_e (i32 (arg_count_result args))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) /\
  keeps private q q'.

Definition byte_call (q : machine) (index position : Wasm_int.Int32.int) (q' : machine)
  : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_byte [word index; word position])
                          (fst q', snd q', f,
                           [v_to_e (i32 (arg_byte_result args
                                          (Z.to_N (Wasm_int.Int32.unsigned index))
                                          (Z.to_N (Wasm_int.Int32.unsigned position))))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) /\
  keeps private q q'.

(* `ready` is any invariant the host keeps between calls. It doesn't depend
   on the contents of tail's memories: rewriting them, at the same size,
   leaves a ready state ready. From a ready state every call is answered as
   above and leads to another ready state. *)
Definition host_model (ready : machine -> Prop) : Prop :=
  (forall q s', ready q -> rewrites private (snd q) s' -> ready (fst q, s')) /\
  (forall q, ready q -> exists q', ready q' /\ read_call q q') /\
  (forall q b, ready q -> exists q', ready q' /\ write_call q b q') /\
  (forall q, ready q -> exists q', ready q' /\ count_call q q') /\
  (forall q index position, ready q -> exists q', ready q' /\ byte_call q index position q').

End Host.

(* Both instances are linked in the state's store, and tail's memories are
   its own. *)
Definition tail_linked (root_m tail_m : module) (root_inst tail_inst : moduleinst)
    (adapter_read adapter_write adapter_count adapter_byte
     root_read root_write root_count root_byte : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
  linked (snd q) tail_m tail_inst (tail_imports root_read root_write root_count root_byte) /\
  owns_memories (snd q) tail_m tail_inst.

(* For every host meeting the model, and every linking the host keeps,
   and every argument list whose arguments are shorter than 2^32 bytes,
   calling tail's `tail` export from any frame and any ready state:
   - with a line count n below `bound` in the accepted grammar, on stdin
     made of complete lines whose final n lines total at most
     `buffer_limit` bytes, returns 0 and stdout gains exactly
     line_suffix n of stdin;
   - with an argument list GNU rejects, returns 1 and stdout is unchanged. *)
Definition tail_stdin (root_m tail_m : module) : Prop :=
  forall stdin stdout args (ready : machine -> Prop) root_inst tail_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte entry,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported root_m root_inst "arg_count" root_count ->
    exported root_m root_inst "arg_byte" root_byte ->
    exported tail_m tail_inst "tail" entry ->
    (forall q, ready q ->
       tail_linked root_m tail_m root_inst tail_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte q) ->
    host_model stdin stdout args adapter_read adapter_write adapter_count adapter_byte
      (inst_mems tail_inst) ready ->
    addressable args ->
    forall q, ready q ->
      (forall n, line_count args = Some n -> n < bound ->
         terminated (stdin (fst q)) ->
         List.length (line_suffix n (stdin (fst q))) <= buffer_limit ->
         exists q',
           (forall caller,
              reduce_trans (fst q, snd q, caller, invocation entry [])
                           (fst q', snd q', caller, [v_to_e (i32 0)])) /\
           stdout (fst q') = stdout (fst q) ++ line_suffix n (stdin (fst q))) /\
      (usage_error args ->
         exists q',
           (forall caller,
              reduce_trans (fst q, snd q, caller, invocation entry [])
                           (fst q', snd q', caller, [v_to_e (i32 1)])) /\
           stdout (fst q') = stdout (fst q)).

End Execution.

(* The tail.lines milestone. root_bytes is the assembled
   targets/root/root.wat and tail_bytes is the submitted tail.wasm,
   embedded by the replay environment. The proof is checked against this
   type exactly:

     Theorem lines_accepted : TailContract.lines root_bytes tail_bytes. *)
Definition lines (root_bytes tail_bytes : list Byte.byte) : Prop :=
  exists root_m tail_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module tail_bytes = Some tail_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @tail_linkable hfc memory root_m tail_m /\
      @tail_stdin hfc memory runtime root_m tail_m.

(* tail's headline: the conjunction of its milestones, in the order
   milestones.json lists them. A scope pull request adds a milestone by
   defining its statement above, adding it here and registering it in
   milestones.json. Proved milestones stay checked. *)
Definition accepted (root_bytes tail_bytes : list Byte.byte) : Prop :=
  window root_bytes tail_bytes /\ lines root_bytes tail_bytes.
