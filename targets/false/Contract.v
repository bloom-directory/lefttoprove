From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* Milestone 1: false fails through root.exit without touching anything
   else. This file is the whole statement a proof is accepted against. Every
   name it mentions is defined here or in RootContract, so a submission
   supplies only the artifact bytes and a proof of each milestone's
   statement, such as `exit_status`. *)

(* false's only outcome: the generic failure, which is root's command status
   for a command that failed. *)
Definition status : Z := command_status true.

Example status_is_one : status = 1%Z.
Proof. reflexivity. Qed.

Example status_in_range : exit_status_in_range status.
Proof. unfold exit_status_in_range, status; simpl; split; discriminate. Qed.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).

(* false's imports: root.exit is root's exit export. Every other import,
   such as root.read_byte or root.write_byte, is linked to an arbitrary
   address, so `_start` must not depend on them. *)
Definition false_imports (root_exit : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root" ->
  import_name = byte_name "exit" -> address = root_exit.

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* Non-vacuity: some store links root, with its exit import bound to the
   adapter and its exit export present, and false, with its root.exit import
   bound to that export and `_start` exported. Without this, an artifact
   with no `_start` export, or one that can't be linked, would make the
   statement hold trivially. *)
Definition false_linkable (root_m false_m : module) : Prop :=
  exists (s : store_record) root_inst false_inst adapter_exit root_exit entry,
    linked s root_m root_inst (root_exit_imports adapter_exit) /\
    linked s false_m false_inst (false_imports root_exit) /\
    exported root_m root_inst "exit" root_exit /\
    exported false_m false_inst "_start" entry.

(* Exits at once with status 1. Whenever root's exit export, called with
   status 1 from any frame in state q, ends in state q' with `final`
   (returning with no values or trapping), calling false's `_start` from any
   frame in q ends the same way, between the same states.

   So the exit call is the run's only interaction with the host: `_start`
   makes no other host call before it, so it reads no input, writes no
   output and changes no host files, whatever the host state represents.
   The store changes only as that exit call changes it. `_start` returns
   right after exit returns, and nothing after the call can change the
   run's status. *)
Definition exits_failing (root_m false_m : module) : Prop :=
  forall root_inst false_inst adapter_exit root_exit entry,
    exported root_m root_inst "exit" root_exit ->
    exported false_m false_inst "_start" entry ->
    forall q,
      linked (snd q) root_m root_inst (root_exit_imports adapter_exit) ->
      linked (snd q) false_m false_inst (false_imports root_exit) ->
      forall q' final,
        exit_end final ->
        (forall f, reduce_trans (fst q, snd q, f, invocation root_exit [i32 status])
                                (fst q', snd q', f, final)) ->
        forall caller,
          reduce_trans (fst q, snd q, caller, invocation entry [])
                       (fst q', snd q', caller, final).

End Execution.

(* The false.exit milestone. root_bytes is the assembled targets/root/root.wat
   and false_bytes is the submitted false.wasm, embedded by the replay
   environment. The proof is checked against this type exactly:

     Theorem exit_status_accepted : FalseContract.exit_status root_bytes false_bytes. *)
Definition exit_status (root_bytes false_bytes : list Byte.byte) : Prop :=
  exists root_m false_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module false_bytes = Some false_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @false_linkable hfc memory root_m false_m /\
      @exits_failing hfc memory runtime root_m false_m.

(* false's headline: the conjunction of its milestones, in the order
   milestones.json lists them. The acceptance check requires this shape, and
   accepts false once every milestone's theorem is checked. A scope pull
   request adds a milestone by defining its statement above, adding it here
   and registering it in milestones.json. Proved milestones stay checked. *)
Definition accepted (root_bytes false_bytes : list Byte.byte) : Prop :=
  exit_status root_bytes false_bytes.
