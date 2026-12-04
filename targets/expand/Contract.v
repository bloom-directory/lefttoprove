From Stdlib Require Import List ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* Column zero is the first column. At an exact stop the next stop is a
   full interval away. Use mathematical integers to avoid wrapping the
   sum of column and padding near the end of the unsigned i32 range. *)
Definition padding (width column : Z) : Z := (width - column mod width)%Z.
Definition unsigned_limit : Z := (2 ^ 32)%Z.
Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).

Example tab_at_stop : padding 4 8 = 4%Z.
Proof. reflexivity. Qed.

Example next_stop_above_i32 : padding 8 4294967295 = 1%Z.
Proof. reflexivity. Qed.

Definition padding_type := Tf [T_num T_i32; T_num T_i32] [T_num T_i32].

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* The helper's inputs come from the caller. No I/O or argument import has
   prescribed behaviour in this milestone. *)
Definition links (s : store_record) (m : module) (inst : moduleinst) :=
  linked s m inst (fun _ _ _ => True).

Definition linkable (m : module) : Prop :=
  exists s inst entry, links s m inst /\ exported m inst "tab_padding" entry.

Definition computes_padding (m : module) : Prop :=
  forall s inst entry,
    links s m inst -> exported m inst "tab_padding" entry ->
    (exists body, lookup_N (s_funcs s) entry =
                  Some (FC_func_native padding_type inst body)) /\
    forall hs caller width column,
      (0 < width < unsigned_limit)%Z ->
      (0 <= column < unsigned_limit)%Z ->
      reduce_trans (hs, s, caller, invocation entry [i32 width; i32 column])
                   (hs, s, caller, [v_to_e (i32 (padding width column))]).
End Execution.

(* Keep the shared artifact explicit for the later stream milestone. *)
Definition tabs (root_bytes expand_bytes : list Byte.byte) : Prop :=
  RootContract.io root_bytes /\
  exists m,
    run_parse_module expand_bytes = Some m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @linkable hfc memory m /\ @computes_padding hfc memory runtime m.

Definition accepted (root_bytes expand_bytes : list Byte.byte) : Prop :=
  tabs root_bytes expand_bytes.
