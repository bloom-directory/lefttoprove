From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

Definition is_slash := Byte.eqb Byte.x2f.

(* Work backwards so trailing slashes and the candidate suffix are prefixes. *)
Fixpoint drop_slashes (bytes : list Byte.byte) : list Byte.byte :=
  match bytes with
  | [] => []
  | b :: rest => if is_slash b then drop_slashes rest else bytes
  end.

Fixpoint take_component (bytes : list Byte.byte) : list Byte.byte :=
  match bytes with
  | [] => []
  | b :: rest => if is_slash b then [] else b :: take_component rest
  end.

Fixpoint strip_prefix (prefix bytes : list Byte.byte) {struct prefix}
  : option (list Byte.byte) :=
  match prefix, bytes with
  | [], _ => Some bytes
  | p :: ps, b :: bs => if Byte.eqb p b then strip_prefix ps bs else None
  | _, _ => None
  end.

Definition basename_output (path suffix : list Byte.byte) : list Byte.byte :=
  let component := take_component (drop_slashes (rev path)) in
  let stem :=
    match suffix, strip_prefix (rev suffix) component with
    | _ :: _, Some (b :: rest) => b :: rest
    | _, _ => component
    end in
  rev stem ++ [Byte.x0a].

Definition valid_path (path : list Byte.byte) : Prop :=
  ~ In Byte.x00 path /\
  (exists b, In b path /\ b <> Byte.x2f).

(* Arguments exclude the program name. Positions must fit root's i32 ABI. *)
Inductive operands : list (list Byte.byte) -> list Byte.byte -> list Byte.byte -> Prop :=
| path_only path : valid_path path -> operands [path] path []
| path_and_suffix path suffix :
    valid_path path -> ~ In Byte.x00 suffix -> operands [path; suffix] path suffix.

Definition addressable (args : list (list Byte.byte)) : Prop :=
  Forall (fun arg => List.length arg < Nat.pow 2 32) args.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).
Definition byte_value (b : Byte.byte) : value := i32 (Z.of_N (Byte.to_N b)).

Definition basename_imports (root_write root_count root_byte root_exit : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root" ->
  (import_name = byte_name "write_byte" -> address = root_write) /\
  (import_name = byte_name "arg_count" -> address = root_count) /\
  (import_name = byte_name "arg_byte" -> address = root_byte) /\
  (import_name = byte_name "exit" -> address = root_exit).

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition machine := (host_state * store_record)%type.

Definition basename_linked (root_m basename_m : module) (root_inst basename_inst : moduleinst)
    (adapter_read adapter_write adapter_count adapter_byte : funcaddr)
    (root_write root_count root_byte root_exit : funcaddr) (s : store_record) : Prop :=
  linked s root_m root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
  linked s basename_m basename_inst
    (basename_imports root_write root_count root_byte root_exit).

Definition basename_exports (root_m basename_m : module) (root_inst basename_inst : moduleinst)
    (root_write root_count root_byte root_exit entry : funcaddr) : Prop :=
  exported root_m root_inst "write_byte" root_write /\
  exported root_m root_inst "arg_count" root_count /\
  exported root_m root_inst "arg_byte" root_byte /\
  exported root_m root_inst "exit" root_exit /\
  exported basename_m basename_inst "_start" entry.

Definition basename_linkable (root_m basename_m : module) : Prop :=
  exists s root_inst basename_inst adapter_read adapter_write adapter_count adapter_byte
         root_write root_count root_byte root_exit entry,
    basename_linked root_m basename_m root_inst basename_inst
      adapter_read adapter_write adapter_count adapter_byte
      root_write root_count root_byte root_exit s /\
    basename_exports root_m basename_m root_inst basename_inst
      root_write root_count root_byte root_exit entry.

Section Host.
Variables (stdin stdout : host_state -> list Byte.byte) (args : list (list Byte.byte))
          (adapter_write adapter_count adapter_byte : funcaddr).

Definition write_call (q : machine) (b : Byte.byte) (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_write [byte_value b])
                          (fst q', snd q', f, [v_to_e (i32 (write_result true))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) ++ [b].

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

Definition host_model (ready : machine -> Prop) : Prop :=
  (forall q b, ready q -> exists q', ready q' /\ write_call q b q') /\
  (forall q, ready q -> exists q', ready q' /\ count_call q q') /\
  (forall q index position, ready q -> exists q', ready q' /\ byte_call q index position q').

End Host.

Definition emits_basename (root_m basename_m : module) : Prop :=
  forall stdin stdout args (ready : machine -> Prop) root_inst basename_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_write root_count root_byte root_exit entry,
    basename_exports root_m basename_m root_inst basename_inst
      root_write root_count root_byte root_exit entry ->
    (forall q, ready q ->
       basename_linked root_m basename_m root_inst basename_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_write root_count root_byte root_exit (snd q)) ->
    host_model stdin stdout args adapter_write adapter_count adapter_byte ready ->
    addressable args ->
    forall q path suffix, ready q -> operands args path suffix ->
      exists mid,
        ready mid /\
        stdin (fst mid) = stdin (fst q) /\
        stdout (fst mid) = stdout (fst q) ++ basename_output path suffix /\
        forall q' final,
          exit_end final ->
          (forall f, reduce_trans (fst mid, snd mid, f, invocation root_exit [i32 0])
                                  (fst q', snd q', f, final)) ->
          forall caller,
            reduce_trans (fst q, snd q, caller, invocation entry [])
                         (fst q', snd q', caller, final).

End Execution.

(* The proof must supply basenames_accepted of this exact type. *)
Definition basenames (root_bytes basename_bytes : list Byte.byte) : Prop :=
  exists root_m basename_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module basename_bytes = Some basename_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @basename_linkable hfc memory root_m basename_m /\
      @emits_basename hfc memory runtime root_m basename_m.

Definition accepted (root_bytes basename_bytes : list Byte.byte) : Prop :=
  basenames root_bytes basename_bytes.
