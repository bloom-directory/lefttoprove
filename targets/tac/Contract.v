From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require RootContract UniqContract.
Import ListNotations.

(* A record payload omits its terminating LF. Forall payload_ok rules out
   treating an LF inside a payload as ordinary data. *)
Definition payload_ok (payload : list Byte.byte) : Prop :=
  ~ In Byte.x0a payload.

Definition encode (payloads : list (list Byte.byte)) : list Byte.byte :=
  List.concat (map (fun payload => payload ++ [Byte.x0a]) payloads).

Definition input_limit : nat := Nat.pow 2 16.

Example reverse_blank_and_binary :
  encode (rev [[Byte.x41; Byte.x00]; []; [Byte.xff; Byte.x0d]]) =
  [Byte.xff; Byte.x0d; Byte.x0a; Byte.x0a; Byte.x41; Byte.x00; Byte.x0a].
Proof. reflexivity. Qed.

(* Root's two byte-stream exports are the command's pinned imports. *)
Definition tac_imports (root_read root_write : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = RootContract.byte_name "root" ->
  (import_name = RootContract.byte_name "read_byte" -> address = root_read) /\
  (import_name = RootContract.byte_name "write_byte" -> address = root_write).

(* Pin the public ABI even when an import or export is unused. Type indices
   and the positions of the imports may vary between implementations. *)
Definition imports_root_io (m : module) : Prop :=
  let has_import := fun import_name signature =>
    exists index,
      In (Build_module_import (RootContract.byte_name "root")
            (RootContract.byte_name import_name) (MID_func index)) (mod_imports m) /\
      lookup_N (mod_types m) index = Some signature in
  has_import "read_byte"%string (Tf [] [T_num T_i32]) /\
  has_import "write_byte"%string (Tf [T_num T_i32] [T_num T_i32]).

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* Use the memory-aware, typed linking and byte-stream host model already
   used for uniq's private buffer. They are parameterized by the module,
   instance and addresses, and make no assumptions about either command. *)
Definition linked_pair (s : store_record) (root_m tac_m : module)
    (root_inst tac_inst : moduleinst)
    (adapter_read adapter_write root_read root_write : funcaddr) : Prop :=
  UniqContract.linked s root_m root_inst
    (RootContract.root_imports adapter_read adapter_write) /\
  UniqContract.linked s tac_m tac_inst (tac_imports root_read root_write).

Definition entry_points (root_m tac_m : module) (root_inst tac_inst : moduleinst)
    (root_read root_write entry : funcaddr) : Prop :=
  RootContract.exported root_m root_inst "read_byte" root_read /\
  RootContract.exported root_m root_inst "write_byte" root_write /\
  RootContract.exported tac_m tac_inst "tac" entry.

Definition linkable (root_m tac_m : module) : Prop :=
  exists s root_inst tac_inst adapter_read adapter_write root_read root_write entry,
    linked_pair s root_m tac_m root_inst tac_inst
      adapter_read adapter_write root_read root_write /\
    entry_points root_m tac_m root_inst tac_inst root_read root_write entry /\
    (exists func, lookup_N (s_funcs s) entry = Some func /\ cl_type func = Tf [] [T_num T_i32]).

Definition reverses_records (root_m tac_m : module) : Prop :=
  forall (stdin stdout : host_state -> list Byte.byte)
         (ready : UniqContract.machine -> Prop)
         root_inst tac_inst adapter_read adapter_write root_read root_write entry,
    UniqContract.stdio_host stdin stdout ready adapter_read adapter_write (inst_mems tac_inst) ->
    (forall q, ready q -> linked_pair (snd q) root_m tac_m root_inst tac_inst
      adapter_read adapter_write root_read root_write) ->
    entry_points root_m tac_m root_inst tac_inst root_read root_write entry ->
    forall q payloads,
      ready q ->
      Forall payload_ok payloads ->
      stdin (fst q) = encode payloads ->
      List.length (encode payloads) <= input_limit ->
      exists q',
        ready q' /\ stdin (fst q') = [] /\
        stdout (fst q') = stdout (fst q) ++ encode (rev payloads) /\
        forall caller,
          reduce_trans (fst q, snd q, caller, RootContract.invocation entry [])
                       (fst q', snd q', caller, [v_to_e (UniqContract.word 0)]).
End Execution.

Definition records (root_bytes tac_bytes : list Byte.byte) : Prop :=
  exists root_m tac_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module tac_bytes = Some tac_m /\
    imports_root_io tac_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory) (runtime : @host hfc memory),
      @linkable hfc memory root_m tac_m /\
      @reverses_records hfc memory runtime root_m tac_m.

Definition accepted (root_bytes tac_bytes : list Byte.byte) : Prop :=
  records root_bytes tac_bytes.
