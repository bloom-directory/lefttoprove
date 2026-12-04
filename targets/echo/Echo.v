From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String
  Relations.Relation_Operators.
From Wasm Require Import datatypes operations memory binary_format_parser opsem.
From RootIO Require Import ArtifactBytes Steps Root.
From Specs Require Import RootContract EchoContract.

Import ListNotations RootContract.
Local Open Scope string_scope.
Local Open Scope list_scope.

Module I32 := Wasm_int.Int32.

(** * The artifact *)

(* The decoded echo.wasm, written as the bodies it runs. *)

Definition literal (n : Z) := BI_const_num (VAL_int32 (I32.repr n)).
Definition empty_block := BT_valtype None.

(* The exported function takes no arguments and returns nothing. *)
Definition empty_type := Tf [] [].

(* write_operand takes the operand's index and returns nothing. *)
Definition operand_type := Tf [T_num T_i32] [].

(* write_operand: copy operand `arg`'s bytes to stdout, until root's argument
   interface answers -1 at the end of the operand. Its frame holds the
   operand index, the position inside the operand, and the byte just read. *)
(* The loop body, as one flat list: read the byte and test it, then (if the
   test says the operand continues) write it and advance, then loop. The
   branch at the test leaves the block, so the rest is discarded when the
   operand is exhausted. *)
Definition wo_inner : expr :=
  [ BI_local_get 0%N; BI_local_get 1%N; BI_call 1%N; BI_local_set 2%N;
    BI_local_get 2%N; literal 255; BI_relop T_i32 (Relop_i (ROI_gt SX_U));
    BI_br_if 1%N;
    BI_local_get 2%N; BI_call 2%N; BI_drop;
    BI_local_get 1%N; literal 1; BI_binop T_i32 (Binop_i BOI_add);
    BI_local_set 1%N;
    BI_br 0%N ].

Definition write_operand_body : expr :=
  [ BI_block empty_block [BI_loop empty_block wo_inner] ].

Definition write_operand_code : module_func :=
  {| modfunc_type := BinNums.Npos (BinNums.xI BinNums.xH);
     modfunc_locals := [T_num T_i32; T_num T_i32];
     modfunc_body := write_operand_body |}.

(* echo's loop body, split into the pieces the proof steps through.

   The separator is a BLOCK nested inside the loop body, so it is named
   separately: the loop body is the exit test, then the separator block, then
   the operand's bytes and the index's advance. *)
Definition echo_sep1 : expr :=
  [ BI_local_get 1%N; BI_testop T_i32 TO_eqz;
    BI_if empty_block [] [ literal 32; BI_call 2%N; BI_drop ] ].
Definition echo_sep2 : expr :=
  [ BI_testop T_i32 TO_eqz; BI_if empty_block [] [ literal 32; BI_call 2%N; BI_drop ] ].

Definition sep_body : expr := echo_sep1.

(* The exit test, split so that the chain can name the tail of each step.
   The test is: the index (local 1) against the count (local 0), unsigned;
   when the index has reached the count the loop is left. *)
Definition echo_test2 : expr :=
  [ BI_local_get 0%N; BI_relop T_i32 (Relop_i (ROI_ge SX_U)); BI_br_if 1%N ].
Definition echo_test3 : expr := [ BI_relop T_i32 (Relop_i (ROI_ge SX_U)); BI_br_if 1%N ].
Definition echo_test4 : expr := [ BI_br_if 1%N ].

Definition echo_test : expr := (BI_local_get 1%N) :: echo_test2.

Definition echo_oper1 : expr := [ BI_local_get 1%N; BI_call 3%N ].
Definition echo_oper2 : expr := [ BI_call 3%N ].
Definition echo_oper3 : expr :=
  [ BI_local_get 1%N; literal 1; BI_binop T_i32 (Binop_i BOI_add);
    BI_local_set 1%N;
    BI_br 0%N ].
Definition echo_oper4 : expr :=
  [ literal 1; BI_binop T_i32 (Binop_i BOI_add);
    BI_local_set 1%N;
    BI_br 0%N ].
Definition echo_oper5 : expr :=
  [ BI_binop T_i32 (Binop_i BOI_add); BI_local_set 1%N; BI_br 0%N ].
Definition echo_oper6 : expr := [ BI_local_set 1%N; BI_br 0%N ].
Definition echo_oper7 : expr := [ BI_br 0%N ].

Definition echo_tail2 : expr := echo_oper1 ++ echo_oper3.

Definition echo_inner : expr :=
  echo_test ++ sep_body ++ echo_tail2.

Lemma to_e_list_app (xs ys : list basic_instruction) :
  to_e_list (xs ++ ys) = to_e_list xs ++ to_e_list ys.
Proof. unfold to_e_list. apply map_app. Qed.

(* The body's first instruction, so the step rules can fire on it: the loop
   body is an append, and to_e_list of an append does not reduce on its
   own. *)
Lemma echo_inner_code :
  to_e_list echo_inner =
    AI_basic (BI_local_get 1%N) :: to_e_list (echo_test2 ++ sep_body ++ echo_tail2).
Proof.
  unfold echo_inner, echo_test.
  rewrite to_e_list_app. simpl.
  reflexivity.
Qed.

Definition echo_loop := BI_loop empty_block echo_inner.

(* After the loop, the line ends with LF. *)
Definition echo_tail : expr := [ literal 10; BI_call 2%N; BI_drop ].

(* echo: print every operand, separated by one ASCII space, and end the line.
   Its frame holds the operand count and the operand index. *)
Definition echo_body : expr :=
  [ BI_call 0%N; BI_local_set 0%N;
    BI_block empty_block [echo_loop];
    literal 10; BI_call 2%N; BI_drop ].

Definition echo_code : module_func :=
  {| modfunc_type := BinNums.Npos (BinNums.xO (BinNums.xO BinNums.xH));
     modfunc_locals := [T_num T_i32; T_num T_i32];
     modfunc_body := echo_body |}.

(* _start: call echo. *)
Definition start_code : module_func :=
  {| modfunc_type := BinNums.Npos (BinNums.xO (BinNums.xO BinNums.xH));
     modfunc_locals := [];
     modfunc_body := [BI_call 4%N] |}.

Definition echo_module : module :=
  {| mod_types := [read_type; arg_byte_type; write_type; operand_type; empty_type];
     mod_funcs := [write_operand_code; echo_code; start_code];
     mod_tables := [];
     mod_mems := [];
     mod_globals := [];
     mod_elems := [];
     mod_datas := [];
     mod_start := None;
     mod_imports :=
       [ {| imp_module := String.list_byte_of_string "root";
            imp_name := String.list_byte_of_string "arg_count";
            imp_desc := MID_func BinNums.N0 |};
         {| imp_module := String.list_byte_of_string "root";
            imp_name := String.list_byte_of_string "arg_byte";
            imp_desc := MID_func (BinNums.Npos BinNums.xH) |};
         {| imp_module := String.list_byte_of_string "root";
            imp_name := String.list_byte_of_string "write_byte";
            imp_desc := MID_func (BinNums.Npos (BinNums.xO BinNums.xH)) |} ];
     mod_exports :=
       [ {| modexp_name := String.list_byte_of_string "echo";
            modexp_desc := MED_func (BinNums.Npos (BinNums.xO (BinNums.xO BinNums.xH))) |};
         {| modexp_name := String.list_byte_of_string "_start";
            modexp_desc := MED_func (BinNums.Npos (BinNums.xI (BinNums.xO BinNums.xH))) |} ] |}.

(* WasmCert decodes the submitted artifact into exactly this module. *)
Lemma echo_decodes : run_parse_module echo_bytes = Some echo_module.
Proof. vm_compute. reflexivity. Qed.

(* The linking shape of the decoded module. *)

Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

Lemma echo_linked_shape (s : store_record) inst root_count root_byte root_write :
  linked s echo_module inst (echo_imports root_count root_byte root_write) ->
  exists own_operand own_echo own_start,
    inst_funcs inst = [root_count; root_byte; root_write; own_operand; own_echo; own_start] /\
    lookup_N (s_funcs s) own_operand = Some (FC_func_native operand_type inst write_operand_code) /\
    lookup_N (s_funcs s) own_echo = Some (FC_func_native empty_type inst echo_code) /\
    lookup_N (s_funcs s) own_start = Some (FC_func_native empty_type inst start_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]].
  cbn [mod_imports mod_funcs echo_module] in Himports, Hown.
  invert_forall2.
  cbn [imp_module imp_name] in *.
  match goal with
  | H2 : (exists _, _) /\ echo_imports _ _ _ _ (String.list_byte_of_string "arg_count") ?a,
    H4 : (exists _, _) /\ echo_imports _ _ _ _ (String.list_byte_of_string "arg_byte") ?b,
    H5 : (exists _, _) /\ echo_imports _ _ _ _ (String.list_byte_of_string "write_byte") ?c |- _ =>
      destruct H2 as [_ H2]; destruct H4 as [_ H4]; destruct H5 as [_ H5];
      pose proof (proj1 (H2 eq_refl) eq_refl);
      pose proof (proj1 (proj2 (H4 eq_refl)) eq_refl);
      pose proof (proj2 (proj2 (H5 eq_refl)) eq_refl);
      subst a b c
  end.
  match goal with
  | H1 : exists type, lookup_N (mod_types echo_module) _ = Some type /\
           lookup_N (s_funcs s) ?a = Some (FC_func_native type inst write_operand_code),
    H3 : exists type, lookup_N (mod_types echo_module) _ = Some type /\
           lookup_N (s_funcs s) ?b = Some (FC_func_native type inst echo_code),
    H6 : exists type, lookup_N (mod_types echo_module) _ = Some type /\
           lookup_N (s_funcs s) ?c = Some (FC_func_native type inst start_code) |- _ =>
      destruct H1 as [t1 [Ht1 Hl1]]; destruct H3 as [t2 [Ht2 Hl2]];
      destruct H6 as [t3 [Ht3 Hl3]];
      cbn in Ht1, Ht2, Ht3; injection Ht1 as <-; injection Ht2 as <-; injection Ht3 as <-;
      exists a, b, c;
      split; [cbn in Hfuncs; exact Hfuncs |];
      split; [exact Hl1 | split; [exact Hl2 | exact Hl3]]
  end.
Qed.

Lemma echo_export_echo inst entry :
  exported echo_module inst "echo" entry ->
  lookup_N (inst_funcs inst) 4%N = Some entry.
Proof.
  intros [index [Hin Hlookup]].
  cbn [mod_exports echo_module] in Hin.
  destruct Hin as [Heq | Hin]; [injection Heq as <-; exact Hlookup |].
  destruct Hin as [Heq | []]. vm_compute in Heq. discriminate.
Qed.

(* The witness: root's store, extended with echo's three functions. *)

Definition witness_echo_inst :=
  Build_moduleinst [read_type; arg_byte_type; write_type; operand_type; empty_type]
    [witness_count; witness_byte; witness_write;
     witness_at 0; witness_at 1; witness_at 2] [] [] [] [] [] [].

Definition witness_echo_store :=
  witness_store_with
    [FC_func_native operand_type witness_echo_inst write_operand_code;
     FC_func_native empty_type witness_echo_inst echo_code;
     FC_func_native empty_type witness_echo_inst start_code].

Lemma witness_echo_linked :
  linked witness_echo_store echo_module witness_echo_inst
    (echo_imports witness_count witness_byte witness_write).
Proof.
  split; [reflexivity |].
  exists [witness_count; witness_byte; witness_write],
    [witness_at 0; witness_at 1; witness_at 2].
  split; [reflexivity |].
  split.
  - apply Forall2_cons.
    + split; [eexists; reflexivity |].
      intros _; split.
      * intro Hname; reflexivity.
      * split.
        -- intro Hname; vm_compute in Hname; discriminate.
        -- intro Hname; vm_compute in Hname; discriminate.
    + apply Forall2_cons.
      * split; [eexists; reflexivity |].
        intros _; split.
        -- intro Hname; vm_compute in Hname; discriminate.
        -- split.
           ++ intro Hname; reflexivity.
           ++ intro Hname; vm_compute in Hname; discriminate.
      * apply Forall2_cons.
        * split; [eexists; reflexivity |].
          intros _; split.
          -- intro Hname; vm_compute in Hname; discriminate.
          -- split.
             ++ intro Hname; vm_compute in Hname; discriminate.
             ++ intro Hname; reflexivity.
        * apply Forall2_nil.
  - apply Forall2_cons.
    + eexists; split; reflexivity.
    + apply Forall2_cons.
      * eexists; split; reflexivity.
      * apply Forall2_cons; [eexists; split; reflexivity |].
        apply Forall2_nil.
Qed.

Lemma witness_echo_exported :
  exported echo_module witness_echo_inst "echo" (witness_at 1).
Proof.
  exists 4%N. split; [left; reflexivity | reflexivity].
Qed.

Lemma echo_is_linkable : echo_linkable root_module echo_module.
Proof.
  destruct witness_exports as [Hread [Hwrite [Hcount Hbyte]]].
  exists witness_echo_store, witness_inst, witness_echo_inst,
    witness_adapter_read, witness_adapter_write, witness_adapter_count,
    witness_adapter_byte, witness_count, witness_byte, witness_write,
    (witness_at 1).
  split; [apply witness_linked |].
  split; [exact witness_echo_linked |].
  split; [exact Hcount |].
  split; [exact Hbyte |].
  split; [exact Hwrite |].
  exact witness_echo_exported.
Qed.

End Linking.

(** * Execution *)

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* The host, the instances, the addresses and the exports the statement
   fixes. *)
Variables (adapter_read adapter_write adapter_count adapter_byte : funcaddr).
Variables (root_count root_byte root_write : funcaddr).
Variables (root_inst echo_inst : moduleinst).
Variables (entry : funcaddr).
Variable Hcount_export : exported root_module root_inst "arg_count" root_count.
Variable Hbyte_export : exported root_module root_inst "arg_byte" root_byte.
Variable Hwrite_export : exported root_module root_inst "write_byte" root_write.
Variable Hecho_export : exported echo_module echo_inst "echo" entry.

(* root's linking in the two forms its forwarding lemmas ask for. *)
Lemma root_arg_link (s : store_record) :
  linked s root_module root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) ->
  linked s root_module root_inst (root_arg_imports adapter_count adapter_byte).
Proof.
  intro H. eapply linked_weaken; [| exact H].
  intros module_name import_name address Hrw Hmodule.
  exact (proj2 Hrw Hmodule).
Qed.

Lemma root_io_link (s : store_record) :
  linked s root_module root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) ->
  linked s root_module root_inst (root_imports adapter_read adapter_write).
Proof.
  intro H. eapply linked_weaken; [| exact H].
  intros module_name import_name address Hrw Hmodule.
  exact (proj1 Hrw Hmodule).
Qed.

(* The linking of both instances, in a state. *)
Definition echo_good (q : machine) : Prop :=
  echo_linked root_module echo_module root_inst echo_inst
    adapter_read adapter_write adapter_count adapter_byte
    root_count root_byte root_write q.

(* The contract's host model answers with count_call, byte_call and
   write_call, each in terms of the operand list and the adapter address.
   They take those as arguments, so the events do too. *)
Definition count_event (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte))
    (q q' : machine) : Prop :=
  echo_good q /\ count_call stdout operands adapter_count q q'.

Definition byte_event (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte))
    (q : machine) (index position : I32.int) (q' : machine) : Prop :=
  echo_good q /\ byte_call stdout operands adapter_byte q index position q'.

Definition write_event (stdout : host_state -> list Byte.byte)
    (q : machine) (b : Byte.byte) (q' : machine) : Prop :=
  echo_good q /\ write_call stdout adapter_write q b q'.

Definition relop (op : relop_i) : basic_instruction := BI_relop T_i32 (Relop_i op).
Definition binop (op : binop_i) : basic_instruction := BI_binop T_i32 (Binop_i op).
Definition num (v : I32.int) : value := VAL_num (VAL_int32 v).
Definition cnt (n : nat) : I32.int := I32.repr (Z.of_nat n).
Definition byte_word (b : Byte.byte) : I32.int := I32.repr (Z.of_N (Byte.to_N b)).
Definition admin_word (v : I32.int) : administrative_instruction := v_to_e (num v).

(* The artifact's frames. write_operand's frame holds the operand index, the
   position inside the operand, and the byte just read; echo's frame holds the
   operand count and the operand index. *)
Definition wo_frame (inst : moduleinst) (arg pos : I32.int) : frame :=
  Build_frame [num arg; num pos; num I32.zero] inst.

Definition echo_frame (inst : moduleinst) (count arg : I32.int) : frame :=
  Build_frame [num count; num arg] inst.

Definition at_code (q : machine) (f : frame) (es : list administrative_instruction) : (host_state * store_record * frame * list administrative_instruction) :=
  (fst q, snd q, f, es).

(* The code of a frame: a value stack and the instructions to run. *)
Definition run_code (stack : list value) (rest : list basic_instruction) : list administrative_instruction :=
  v_to_e_list (rev stack) ++ to_e_list rest.

(* --- the step rules, in the shape the proof uses them --- *)

Lemma lift_hole {k} (hole : lholed k) q f es q' f' es' :
  reduce_trans (at_code q f es) (at_code q' f' es') ->
  reduce_trans (at_code q f (lfill hole es)) (at_code q' f' (lfill hole es')).
Proof.
  intro Hrun.
  set (lift := fun (c : (host_state * store_record * frame * list administrative_instruction)) =>
    let '(hs, s, fr, code) := c in (hs, s, fr, lfill hole code)).
  change (reduce_trans (lift (at_code q f es)) (lift (at_code q' f' es'))).
  induction Hrun.
  - apply rt_step.
    destruct x as [[[hs s] f0] body], y as [[[hs' s'] f1] body']; simpl in *.
    eapply r_label; [exact H | reflexivity | reflexivity].
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma v_to_e_list_app xs ys : v_to_e_list (xs ++ ys) = v_to_e_list xs ++ v_to_e_list ys.
Proof. unfold v_to_e_list. apply List.map_app. Qed.


Lemma v_to_e_list_snoc stack v :
  v_to_e_list (rev (v :: stack)) = v_to_e_list (rev stack) ++ [v_to_e v].
Proof. simpl. now rewrite v_to_e_list_app. Qed.

Lemma run_code_push stack v rest :
  run_code (v :: stack) rest = v_to_e_list (rev stack) ++ [v_to_e v] ++ to_e_list rest.
Proof. unfold run_code. rewrite v_to_e_list_snoc. now rewrite <- List.app_assoc. Qed.

Lemma eqz_bool a : app_testop_i i32m TO_eqz (wasm_bool a) = negb a.
Proof. destruct a; reflexivity. Qed.

Lemma local_step q f stack top es rest q' f' out :
  reduce (fst q) (snd q) f (v_to_e_list (rev top) ++ to_e_list es) (fst q') (snd q') f'
    (v_to_e_list (rev out)) ->
  reduce_trans (at_code q f (run_code (top ++ stack) (es ++ rest)))
               (at_code q' f' (run_code (out ++ stack) rest)).
Proof.
  intro H. apply rt_step. unfold run_code.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)); [exact H | |].
  - simpl. rewrite rev_app_distr, v_to_e_list_app. unfold to_e_list. rewrite List.map_app.
    now rewrite <- !List.app_assoc.
  - simpl. rewrite rev_app_distr, v_to_e_list_app. now rewrite <- !List.app_assoc.
Qed.


(* The call rule in the run_code shape: the arguments are already on the
   value stack, and the call replaces them with the results. *)
Lemma call_rule q q' f stack i a args results rest :
  lookup_N (inst_funcs (f_inst f)) i = Some a ->
  reduce_trans (at_code q f (invocation a args)) (at_code q' f (v_to_e_list results)) ->
  reduce_trans (at_code q f (run_code (rev args ++ stack) (BI_call i :: rest)))
               (at_code q' f (run_code (rev results ++ stack) rest)).
Proof.
  intros Ha Hcall.
  eapply (step_then q f _ q f (v_to_e_list (rev stack) ++ invocation a args ++ to_e_list rest)).
  { eapply r_label with (lh := LH_base (rev stack ++ args) (to_e_list rest))
      (es := [AI_basic (BI_call i)]) (es' := [AI_invoke a]).
    - apply r_call; exact Ha.
    - unfold run_code. simpl. rewrite rev_app_distr, rev_involutive, !v_to_e_list_app.
      now rewrite <- !List.app_assoc.
    - unfold invocation. simpl. rewrite v_to_e_list_app. now rewrite <- !List.app_assoc. }
  pose proof (lift_hole (LH_base (rev stack) (to_e_list rest)) _ _ _ _ _ _ Hcall) as H.
  simpl in H.
  unfold run_code. rewrite rev_app_distr, rev_involutive, v_to_e_list_app, <- List.app_assoc.
  exact H.
Qed.


(* The i32 addition, and the lookup in an updated frame's locals. *)

Lemma binop_rule q f stack a b op r rest :
  app_binop (Binop_i op) (VAL_int32 a) (VAL_int32 b) = Some (VAL_int32 r) ->
  reduce_trans (at_code q f (run_code (num b :: num a :: stack) (binop op :: rest)))
    (at_code q f (run_code (num r :: stack) rest)).
Proof.
  intro H.
  apply (local_step q f stack [num b; num a] [binop op] rest q f [num r]).
  apply r_simple. eapply rs_binop_success; [reflexivity | exact H].
Qed.

Lemma add_rule q f stack a b rest :
  reduce_trans (at_code q f (run_code (num b :: num a :: stack) (binop BOI_add :: rest)))
    (at_code q f (run_code (num (I32.add a b) :: stack) rest)).
Proof.
  apply (binop_rule q f stack a b BOI_add (I32.add a b) rest).
  reflexivity.
Qed.

Lemma set_nth_lookup {A} (d y : A) l n i :
  n < List.length l ->
  nth_error (seq.set_nth d l n y) i = if Nat.eqb i n then Some y else nth_error l i.
Proof.
  revert n i; induction l as [| x l IH]; intros [| n] [| i] Hn; simpl in *; try lia;
    try reflexivity.
  apply IH. lia.
Qed.

Lemma set_nth_length {A} (d y : A) l n :
  n < List.length l -> List.length (seq.set_nth d l n y) = List.length l.
Proof.
  revert n; induction l as [| x l IH]; intros [| n] Hn; simpl in *; try lia; try reflexivity.
  rewrite IH by lia. reflexivity.
Qed.

Lemma get_rule q f stack j v rest :
  lookup_N (f_locs f) j = Some v ->
  reduce_trans (at_code q f (run_code stack (BI_local_get j :: rest)))
               (at_code q f (run_code (v :: stack) rest)).
Proof.
  intro Hj. apply (local_step q f stack [] [BI_local_get j] rest q f [v]).
  apply r_local_get; exact Hj.
Qed.

Lemma set_rule q f stack j v rest locs :
  N.to_nat j < List.length (f_locs f) ->
  locs = seq.set_nth (VAL_num (VAL_int32 I32.zero)) (f_locs f) (N.to_nat j) v ->
  reduce_trans (at_code q f (run_code (v :: stack) (BI_local_set j :: rest)))
               (at_code q (Build_frame locs (f_inst f)) (run_code stack rest)).
Proof.
  intros Hj Hlocs.
  apply (local_step q f stack [v] [BI_local_set j] rest q _ []).
  eapply r_local_set with (vd := VAL_num (VAL_int32 I32.zero));
    [reflexivity | exact (ssrbool.introT ssrnat.ltP Hj) | exact Hlocs].
Qed.

Lemma const_rule q f stack c rest :
  reduce_trans (at_code q f (run_code stack (BI_const_num c :: rest)))
               (at_code q f (run_code (VAL_num c :: stack) rest)).
Proof. rewrite run_code_push. apply rt_refl. Qed.

Lemma relop_rule q f stack a b op rest :
  reduce_trans (at_code q f (run_code (num b :: num a :: stack) (relop op :: rest)))
    (at_code q f (run_code (num (wasm_bool (app_relop (Relop_i op) (VAL_int32 a) (VAL_int32 b))) :: stack) rest)).
Proof.
  apply (local_step q f stack [num b; num a] [relop op] rest q f [_]).
  apply r_simple, rs_relop. reflexivity.
Qed.

Lemma br_if_true_rule q f stack i rest :
  reduce_trans (at_code q f (run_code (num I32.one :: stack) (BI_br_if i :: rest)))
               (at_code q f (run_code stack (BI_br i :: rest))).
Proof.
  apply rt_step. unfold run_code at 1. rewrite v_to_e_list_snoc, <- List.app_assoc.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num I32.one); AI_basic (BI_br_if i)]) (es' := [AI_basic (BI_br i)]).
  - apply r_simple, rs_br_if_true. discriminate.
  - reflexivity.
  - reflexivity.
Qed.

Lemma br_if_false_rule q f stack i rest :
  reduce_trans (at_code q f (run_code (num I32.zero :: stack) (BI_br_if i :: rest)))
               (at_code q f (run_code stack rest)).
Proof.
  apply (local_step q f stack [num I32.zero] [BI_br_if i] rest q f []).
  apply r_simple, rs_br_if_false. reflexivity.
Qed.

Lemma eqz_rule q f stack a rest :
  reduce_trans (at_code q f (run_code (num (wasm_bool a) :: stack) (BI_testop T_i32 TO_eqz :: rest)))
    (at_code q f (run_code (num (wasm_bool (negb a)) :: stack) rest)).
Proof.
  apply (local_step q f stack [num (wasm_bool a)] [BI_testop T_i32 TO_eqz] rest q f [_]).
  rewrite <- eqz_bool. apply r_simple, rs_testop_i32.
Qed.

(* --- write_operand's loop --- *)

Definition wo_loop := BI_loop empty_block wo_inner.

Definition wo_exit_hole : lholed 1 := LH_rec [] 0 [] (LH_base [] []) [].
Definition wo_loop_hole : lholed 2 :=
  LH_rec [] 0 [] (LH_rec [] 0 [AI_basic wo_loop] (LH_base [] []) []) [].
Definition enter_wo : list administrative_instruction := lfill wo_exit_hole [AI_basic wo_loop].
Definition in_wo (es : list administrative_instruction) : list administrative_instruction :=
  lfill wo_loop_hole es.

Lemma wo_unroll q f :
  reduce_trans (at_code q f enter_wo) (at_code q f (in_wo (run_code [] wo_inner))).
Proof.
  apply rt_step.
  eapply r_label with (lh := wo_exit_hole) (es := [AI_basic wo_loop]).
  - eapply r_loop with (vs := []) (t1s := []) (t2s := []); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma wo_repeat q f :
  reduce_trans (at_code q f (in_wo (run_code [] [BI_br 0%N]))) (at_code q f enter_wo).
Proof.
  apply rt_step.
  eapply r_label with (lh := wo_exit_hole).
  - apply r_simple.
    eapply rs_br with (vs := []) (lh := LH_base [] []) (i := 0); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma wo_exit q f rest :
  reduce_trans (at_code q f (in_wo (run_code [] (BI_br 1%N :: rest)))) (at_code q f []).
Proof.
  apply rt_step.
  eapply r_label with (lh := LH_base [] []).
  - apply r_simple.
    eapply rs_br with (vs := []) (i := 1)
      (lh := LH_rec [] 0 [AI_basic wo_loop] (LH_base [] (to_e_list rest ++ [])) []); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(* --- the i32 arithmetic the proof needs --- *)

Definition small (n : nat) : Prop := (Z.of_nat n < 4294967296)%Z.

Lemma word_cnt n : word (cnt n) = num (cnt n).
Proof. reflexivity. Qed.

Lemma cnt_succ n : I32.add (cnt n) I32.one = cnt (S n).
Proof.
  unfold cnt. rewrite I32.add_unsigned. apply I32.eqm_samerepr.
  rewrite Nat2Z.inj_succ, <- Z.add_1_r.
  apply I32.eqm_add; [apply I32.eqm_unsigned_repr_l, I32.eqm_refl | apply I32.eqm_refl].
Qed.

Lemma unsigned_cnt n : small n -> I32.unsigned (cnt n) = Z.of_nat n.
Proof.
  unfold small, cnt. intro H. apply I32.unsigned_repr.
  assert (I32.max_unsigned = 4294967295%Z) as -> by reflexivity. lia.
Qed.

Lemma byte_in_range b :
  wasm_bool (app_relop (Relop_i (ROI_gt SX_U)) (VAL_int32 (byte_word b)) (VAL_int32 (I32.repr 255)))
  = I32.zero.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma minus_one_gt_255 :
  wasm_bool (app_relop (Relop_i (ROI_gt SX_U)) (VAL_int32 (I32.repr (-1))) (VAL_int32 (I32.repr 255)))
  = I32.one.
Proof. vm_compute. reflexivity. Qed.


(* echo's own loop, and the separator's nested block inside it.

   echo's body is: call arg_count into local 0; a block around the loop; and
   after the block the LF. So the block's continuation is the LF write, and
   the separator is a block nested inside the loop body — one level deeper
   than write_operand's holes. The pieces themselves (echo_inner, echo_loop
   and echo_tail) are defined above, with the module's body. *)

Definition echo_exit_hole : lholed 1 := LH_rec [] 0 [] (LH_base [] []) (to_e_list echo_tail).
Definition echo_loop_hole : lholed 2 :=
  LH_rec [] 0 [] (LH_rec [] 0 [AI_basic echo_loop] (LH_base [] []) []) (to_e_list echo_tail).
Definition enter_echo : list administrative_instruction := lfill echo_exit_hole [AI_basic echo_loop].
Definition in_echo (es : list administrative_instruction) : list administrative_instruction :=
  lfill echo_loop_hole es.

Lemma echo_unroll q f :
  reduce_trans (at_code q f enter_echo) (at_code q f (in_echo (run_code [] echo_inner))).
Proof.
  apply rt_step.
  eapply r_label with (lh := echo_exit_hole) (es := [AI_basic echo_loop]).
  - eapply r_loop with (vs := []) (t1s := []) (t2s := []); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma echo_repeat q f :
  reduce_trans (at_code q f (in_echo (run_code [] [BI_br 0%N]))) (at_code q f enter_echo).
Proof.
  apply rt_step.
  eapply r_label with (lh := echo_exit_hole).
  - apply r_simple.
    eapply rs_br with (vs := []) (lh := LH_base [] []) (i := 0); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma echo_exit q f :
  reduce_trans (at_code q f (in_echo (run_code [] [BI_br 1%N]))) (at_code q f (to_e_list echo_tail)).
Proof.
  apply rt_step.
  eapply r_label with (lh := LH_base [] (to_e_list echo_tail)).
  - apply r_simple.
    eapply rs_br with (vs := []) (i := 1)
      (lh := LH_rec [] 0 [AI_basic echo_loop] (LH_base [] []) []); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(* The host's answers, and the forwarding lemmas that reach them. *)

Lemma call_root_byte (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte))
    q q' f (index position : I32.int) :
  byte_event stdout operands q index position q' ->
  reduce_trans (at_code q f (invocation root_byte [word index; word position]))
               (at_code q' f [admin_word (I32.repr (arg_byte_result operands
                                          (Z.to_N (Wasm_int.Int32.unsigned index))
                                          (Z.to_N (Wasm_int.Int32.unsigned position))))]).
Proof.
  intros [Hgood Hcall].
  eapply root_arg_byte_forwards;
    [exact (root_arg_link (snd q) (proj1 Hgood)) | exact Hbyte_export |].
  unfold byte_call in Hcall. exact (proj1 Hcall).
Qed.

Lemma call_root_write (stdout : host_state -> list Byte.byte)
    q q' f (b : Byte.byte) :
  write_event stdout q b q' ->
  reduce_trans (at_code q f (invocation root_write [byte_value b]))
               (at_code q' f [admin_word (I32.repr (write_result true))]).
Proof.
  intros [Hgood Hcall].
  eapply root_write_forwards;
    [exact (root_io_link (snd q) (proj1 Hgood)) | exact Hwrite_export |].
  unfold write_call in Hcall. exact (proj1 Hcall).
Qed.

(* The host's answer at a position: the byte there, or -1 past the end. *)

Lemma arg_byte_at (operands : list (list Byte.byte)) (arg pos : nat)
    (op : list Byte.byte) (b : Byte.byte) :
  nth_error operands arg = Some op ->
  nth_error op pos = Some b ->
  arg_byte_result operands (N.of_nat arg) (N.of_nat pos) = Z.of_N (Byte.to_N b).
Proof.
  intros Hop Hpos. unfold arg_byte_result.
  rewrite Nat2N.id, Hop, Nat2N.id, Hpos. reflexivity.
Qed.

Lemma arg_byte_past_end (operands : list (list Byte.byte)) (arg : nat)
    (op : list Byte.byte) :
  nth_error operands arg = Some op ->
  arg_byte_result operands (N.of_nat arg) (N.of_nat (List.length op)) = (-1)%Z.
Proof.
  intros Hop. unfold arg_byte_result.
  rewrite Nat2N.id, Hop, Nat2N.id.
  assert (Hn : nth_error op (List.length op) = @None Byte.byte)
    by (apply (proj2 (nth_error_None op (List.length op))); apply Nat.le_refl).
  rewrite Hn. reflexivity.
Qed.

(* The position as the host reads it: unsigned. *)
Lemma unsigned_cnt_nat (n : nat) :
  small n -> Z.to_N (Wasm_int.Int32.unsigned (cnt n)) = N.of_nat n.
Proof.
  intro H. rewrite unsigned_cnt by exact H.
  destruct n as [| n]; [reflexivity |].
  unfold Z.to_N, Z.of_nat. simpl. reflexivity.
Qed.


(* The host's answers, as the loop sees them. *)
Definition byte_model (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte)) (ready : machine -> Prop) : Prop :=
  forall q index position, ready q ->
    exists q', ready q' /\ byte_event stdout operands q index position q'.

Definition write_model (stdout : host_state -> list Byte.byte)
    (ready : machine -> Prop) : Prop :=
  forall q b, ready q ->
    exists q', ready q' /\ write_event stdout q b q'.

(* The value the host answers a byte call with, as an i32, and the local it
   lands in. *)
Definition byte_answer (operands : list (list Byte.byte)) (arg pos : nat) : I32.int :=
  I32.repr (arg_byte_result operands (N.of_nat arg) (N.of_nat pos)).

(* The instance's function table: the three imports, then the module's own
   functions. Index 1 is root's arg_byte, index 2 is root's write_byte. *)
Lemma echo_funcs (s : store_record) (inst : moduleinst) :
  linked s echo_module inst (echo_imports root_count root_byte root_write) ->
  exists own_operand own_echo own_start,
    inst_funcs inst = [root_count; root_byte; root_write;
                       own_operand; own_echo; own_start].
Proof.
  intro Hlink.
  destruct (echo_linked_shape s inst root_count root_byte root_write Hlink)
    as [a [b [c [Hfuncs _]]]].
  exists a, b, c. exact Hfuncs.
Qed.

(* The call to root's arg_byte inside the loop body, in the run_code shape:
   the arguments are already on the value stack, index first then position. *)
Lemma call_root_byte_run (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte)) q q' f (arg pos : nat) rest
    (Hinst : f_inst f = echo_inst)
    (Hbyte : byte_event stdout operands q (cnt arg) (cnt pos) q') :
  reduce_trans
    (at_code q f (run_code [num (cnt pos); num (cnt arg)] (BI_call 1%N :: rest)))
    (at_code q' f
      (run_code [num (I32.repr (arg_byte_result operands (Z.to_N (Wasm_int.Int32.unsigned (cnt arg)))
                                              (Z.to_N (Wasm_int.Int32.unsigned (cnt pos)))))] rest)).
Proof.
  unfold byte_event in Hbyte.
  destruct Hbyte as [Hgood Hcall].
  unfold byte_call in Hcall.
  destruct Hcall as [Hred Hstdout].
  destruct (echo_funcs (snd q) echo_inst (proj2 Hgood)) as [oa [ob [oc Hfuncs]]].
  assert (Hlookup : lookup_N (inst_funcs (f_inst f)) 1%N = Some root_byte).
  { rewrite Hinst, Hfuncs. reflexivity. }
  unfold run_code. simpl.
  replace (v_to_e_list (rev [num (cnt pos); num (cnt arg)]) ++ to_e_list (BI_call 1%N :: rest))
    with (v_to_e_list [] ++ v_to_e_list [word (cnt arg); word (cnt pos)]
           ++ AI_basic (BI_call 1%N) :: to_e_list rest) by reflexivity.
  eapply (prefix_call q q' f 1%N root_byte [] [word (cnt arg); word (cnt pos)]
             [word (I32.repr (arg_byte_result operands
                                (Z.to_N (Wasm_int.Int32.unsigned (cnt arg)))
                                (Z.to_N (Wasm_int.Int32.unsigned (cnt pos)))))]
             (to_e_list rest)).
  - (* the import at index 1 is root's arg_byte *)
    exact Hlookup.
  - (* the call itself: root's arg_byte forwards to the adapter *)
    eapply call_root_byte.
    split; [exact Hgood |]. split; [exact Hred |]. exact Hstdout.
Qed.


(* Every operand in the list is shorter than the i32 limit. *)
Lemma forall_incl (P : list Byte.byte -> Prop) (l : list (list Byte.byte)) :
  Forall P l -> forall x, In x l -> P x.
Proof. intros Hall x Hin. exact (proj1 (Forall_forall P l) Hall x Hin). Qed.

(* skipn at a position whose element is known. *)
Lemma skipn_nth (l : list Byte.byte) (n : nat) (x : Byte.byte) :
  nth_error l n = Some x -> List.skipn n l = x :: List.skipn (S n) l.
Proof.
  revert n x.
  induction l as [| y l IH]; intros n x Hn.
  - destruct n; simpl in Hn; discriminate.
  - destruct n as [| n].
    + simpl in Hn. injection Hn as Hn. subst y. simpl. reflexivity.
    + simpl in Hn. simpl.
      rewrite (IH n x Hn). reflexivity.
Qed.

(* The call to root's write_byte inside the loop body, in the run_code shape:
   the byte is already on the value stack. *)
Lemma call_root_write_run (stdout : host_state -> list Byte.byte)
    q q' f (b : Byte.byte) rest
    (Hinst : f_inst f = echo_inst)
    (Hwrite : write_event stdout q b q') :
  reduce_trans
    (at_code q f (run_code [byte_value b] (BI_call 2%N :: rest)))
    (at_code q' f
      (run_code [num (I32.repr (write_result true))] rest)).
Proof.
  unfold write_event in Hwrite.
  destruct Hwrite as [Hgood Hcall].
  unfold write_call in Hcall.
  destruct Hcall as [Hred Hstdout].
  destruct (echo_funcs (snd q) echo_inst (proj2 Hgood)) as [oa [ob [oc Hfuncs]]].
  assert (Hlookup : lookup_N (inst_funcs (f_inst f)) 2%N = Some root_write).
  { rewrite Hinst, Hfuncs. reflexivity. }
  unfold run_code. simpl.
  replace (v_to_e_list (rev [byte_value b]) ++ to_e_list (BI_call 2%N :: rest))
    with (v_to_e_list [] ++ v_to_e_list [byte_value b] ++ AI_basic (BI_call 2%N) :: to_e_list rest)
    by reflexivity.
  eapply (prefix_call q q' f 2%N root_write [] [byte_value b]
             [word (I32.repr (write_result true))] (to_e_list rest)).
  - exact Hlookup.
  - (* the call itself *)
    eapply call_root_write.
    split; [exact Hgood |]. split; [exact Hred |]. exact Hstdout.
Qed.
Lemma call_root_write_run_code (stdout : host_state -> list Byte.byte)
    q q' f (b : Byte.byte) code
    (Hinst : f_inst f = echo_inst)
    (Hwrite : write_event stdout q b q') :
  reduce_trans
    (at_code q f (run_code [byte_value b] (BI_call 2%N :: code)))
    (at_code q' f
      (run_code [num (I32.repr (write_result true))] code)).
Proof.
  unfold write_event in Hwrite.
  destruct Hwrite as [Hgood Hcall].
  unfold write_call in Hcall.
  destruct Hcall as [Hred Hstdout].
  destruct (echo_funcs (snd q) echo_inst (proj2 Hgood)) as [oa [ob [oc Hfuncs]]].
  assert (Hlookup : lookup_N (inst_funcs (f_inst f)) 2%N = Some root_write).
  { rewrite Hinst, Hfuncs. reflexivity. }
  unfold run_code. simpl.
  replace (v_to_e_list (rev [byte_value b]) ++ to_e_list (BI_call 2%N :: code))
    with (v_to_e_list [] ++ v_to_e_list [byte_value b] ++ AI_basic (BI_call 2%N) :: to_e_list code)
    by reflexivity.
  eapply (prefix_call q q' f 2%N root_write [] [byte_value b]
             [word (I32.repr (write_result true))] (to_e_list code)).
  - exact Hlookup.
  - eapply call_root_write.
    split; [exact Hgood |]. split; [exact Hred |]. exact Hstdout.
Qed.


(* Dropping the top of the value stack. *)
Lemma drop_rule q f stack v rest :
  reduce_trans (at_code q f (run_code (v :: stack) (BI_drop :: rest)))
               (at_code q f (run_code stack rest)).
Proof.
  apply (local_step q f stack [v] [BI_drop] rest q f []).
  apply r_simple. apply rs_drop.
Qed.






(* The call to root's arg_count, in the run_code shape: no arguments. *)
Lemma call_root_count_run (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte)) q q' f rest
    (Hinst : f_inst f = echo_inst)
    (Hcount : count_event stdout operands q q') :
  reduce_trans
    (at_code q f (run_code [] (BI_call 0%N :: rest)))
    (at_code q' f
      (run_code [num (I32.repr (arg_count_result operands))] rest)).
Proof.
  unfold count_event in Hcount.
  destruct Hcount as [Hgood Hcall].
  unfold count_call in Hcall.
  destruct Hcall as [Hred Hstdout].
  destruct (echo_funcs (snd q) echo_inst (proj2 Hgood)) as [oa [ob [oc Hfuncs]]].
  assert (Hlookup : lookup_N (inst_funcs (f_inst f)) 0%N = Some root_count).
  { rewrite Hinst, Hfuncs. reflexivity. }
  unfold run_code. simpl.
  replace (v_to_e_list (rev []) ++ to_e_list (BI_call 0%N :: rest))
    with (v_to_e_list [] ++ v_to_e_list [] ++ AI_basic (BI_call 0%N) :: to_e_list rest)
    by reflexivity.
  eapply (prefix_call q q' f 0%N root_count [] []
             [word (I32.repr (arg_count_result operands))] (to_e_list rest)).
  - exact Hlookup.
  - (* the call itself: root's arg_count forwards to the adapter *)
    eapply root_arg_count_forwards.
    + exact (root_arg_link (snd q) (proj1 Hgood)).
    + exact Hcount_export.
    + exact Hred.
Qed.

(* write_operand copies operand `arg`'s bytes to stdout, from position `pos`
   to the end of the operand, and stops there.

   The byte local is scratch: it holds the byte just read, so the frame is
   not determined by the induction variable and the byte value is quantified. *)
Lemma wo_runs (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte)) (ready : machine -> Prop)
    (arg : nat) (op : list Byte.byte) :
  nth_error operands arg = Some op ->
  addressable operands ->
  forall (k pos : nat) (b : I32.int) q,
    pos + k = List.length op ->
    ready q ->
    byte_model stdout operands ready ->
    write_model stdout ready ->
    exists q' (b' : I32.int),
      ready q' /\
      stdout (fst q') = stdout (fst q) ++ List.skipn pos op /\
      reduce_trans
        (at_code q (Build_frame [num (cnt arg); num (cnt pos); num b] echo_inst) enter_wo)
        (at_code q' (Build_frame [num (cnt arg); num (cnt (List.length op)); num b'] echo_inst) []).
Proof.
  intros Hnth Haddr k. induction k as [| k IH];
    intros pos b q Hk Hready Hbytes Hwrites.
  - rewrite Nat.add_0_r in Hk. subst pos.
    (* the operand is exhausted: the host answers -1, the loop leaves *)
    destruct (Hbytes q (cnt arg) (cnt (List.length op)) Hready) as [q1 [Hready1 Hbyte]].
    unfold byte_event in Hbyte.
    destruct Hbyte as [Hgood Hcall].
    destruct Hcall as [Hred Hstdout_read].
    exists q1, (I32.repr (-1)). split; [exact Hready1 |].
    split; [rewrite List.skipn_all; rewrite Hstdout_read; rewrite List.app_nil_r; reflexivity |].
    eapply rt_trans; [apply wo_unroll |]. eapply rt_trans; [| apply wo_exit].
    apply lift_hole. unfold wo_inner, relop.
    (* get the operand index and the position *)
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
    (* call root's arg_byte: the host answers -1 *)
    eapply rt_trans.
    { apply (call_root_byte_run stdout operands); [reflexivity |].
      split; [exact Hgood |]. split; [exact Hred |]. exact Hstdout_read. }
    (* the answer's index and position, in the shape the arithmetic uses *)
    assert (Harg : Z.to_N (Wasm_int.Int32.unsigned (cnt arg)) = N.of_nat arg).
    { apply unsigned_cnt_nat.
      (* arg is below the operand count, which is below the i32 limit *)
      destruct Haddr as [Hcount _].
      unfold small. unfold i32_limit in Hcount.
      assert (Hlt : arg < List.length operands).
      { apply nth_error_Some. rewrite Hnth. discriminate. }
      assert (Hcount' : (Z.of_nat (List.length operands) < 4294967296)%Z) by exact Hcount.
      lia. }
    assert (Hpos : Z.to_N (Wasm_int.Int32.unsigned (cnt (List.length op)))
                    = N.of_nat (List.length op)).
    { apply unsigned_cnt_nat.
      destruct Haddr as [_ Hall].
      assert (Hin : In op operands)
        by (apply nth_error_In with (n := arg); exact Hnth).
      pose proof (forall_incl _ _ Hall op Hin) as Hlen.
      unfold small, i32_limit in *. lia. }
    assert (Hres : arg_byte_result operands (N.of_nat arg) (N.of_nat (List.length op)) = (-1)%Z)
      by (apply arg_byte_past_end; exact Hnth).
    rewrite Harg, Hpos in *.
    (* set the byte local: it holds the host's answer, which is -1 *)
    eapply rt_trans.
    { apply set_rule with (j := 2%N)
        (locs := [num (cnt arg); num (cnt (List.length op));
                  num (I32.repr (arg_byte_result operands (N.of_nat arg)
                                                    (N.of_nat (List.length op))))]).
      - simpl. lia.
      - rewrite Hres. reflexivity. }
    (* get the byte local and compare it with 255: -1 is unsigned-greater *)
    eapply rt_trans.
    { apply get_rule with (j := 2%N). reflexivity. }
    eapply rt_trans.
    { apply const_rule. }
    eapply rt_trans.
    { apply relop_rule. }
    rewrite Hres, minus_one_gt_255.
    apply br_if_true_rule.

  - (* the inductive step: there is a byte at position pos *)
    assert (Hpos_lt : pos < List.length op) by lia.
    assert (Hsmall_pos : small pos).
    { assert (Hin : In op operands)
        by (apply nth_error_In with (n := arg); exact Hnth).
      pose proof (forall_incl _ _ (proj2 Haddr) op Hin) as Hlen.
      unfold small, i32_limit in *. lia. }
    assert (Hsmall_arg : small arg).
    { destruct Haddr as [Hcount _].
      unfold small. unfold i32_limit in Hcount.
      assert (Hlt : arg < List.length operands).
      { apply nth_error_Some. rewrite Hnth. discriminate. }
      assert (Hcount' : (Z.of_nat (List.length operands) < 4294967296)%Z) by exact Hcount.
      lia. }
    (* the byte at position pos *)
    destruct (nth_error op pos) as [bb |] eqn:Hb; [| apply nth_error_None in Hb; lia].
    (* the host answers that byte *)
    destruct (Hbytes q (cnt arg) (cnt pos) Hready) as [q1 [Hready1 Hbyte]].
    unfold byte_event in Hbyte.
    destruct Hbyte as [Hgood Hcall].
    destruct Hcall as [Hred Hstdout_read].
    assert (Harg : Z.to_N (Wasm_int.Int32.unsigned (cnt arg)) = N.of_nat arg)
      by (apply unsigned_cnt_nat; exact Hsmall_arg).
    assert (Hpos' : Z.to_N (Wasm_int.Int32.unsigned (cnt pos)) = N.of_nat pos)
      by (apply unsigned_cnt_nat; exact Hsmall_pos).
    assert (Hres : arg_byte_result operands (N.of_nat arg) (N.of_nat pos) = Z.of_N (Byte.to_N bb)).
    { apply (arg_byte_at operands arg pos op bb); assumption. }
    (* the host writes the byte *)
    destruct (Hwrites q1 bb Hready1) as [q2 [Hready2 Hwrite]].
    unfold write_event in Hwrite.
    destruct Hwrite as [Hgood2 Hwcall].
    destruct Hwcall as [Hwred Hwstdout].
    (* apply the induction hypothesis to the rest of the operand *)
    assert (Hk' : S pos + k = List.length op) by lia.
    destruct (IH (S pos) (byte_word bb) q2 Hk' Hready2 Hbytes Hwrites) as
      [q3 [b3 [Hready3 [Hout3 Hrun3]]]].
    exists q3, b3. split; [exact Hready3 |].
    split.
    { (* the stdout accumulates the byte, then the rest of the operand *)
      rewrite Hout3, Hwstdout.
      rewrite (skipn_nth op pos bb Hb).
      rewrite <- List.app_assoc.
      (* the byte read did not change stdout *)
      rewrite <- Hstdout_read.
      reflexivity. }
    (* the reduction: one iteration, then the induction hypothesis's *)
    eapply rt_trans; [apply wo_unroll |].
    eapply rt_trans; [| exact Hrun3].
    eapply rt_trans; [| apply wo_repeat].
    apply (lift_hole wo_loop_hole). unfold wo_inner, relop, binop, literal.
    (* the goal: run_code [] wo_inner reduces to run_code [] [BI_br 0%N] *)
    (* get the operand index and the position *)
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
    (* call root's arg_byte: the host answers the byte at pos *)
    eapply rt_trans.
    { apply (call_root_byte_run stdout operands); [reflexivity |].
      split; [exact Hgood |]. split; [exact Hred |]. exact Hstdout_read. }
    rewrite Harg, Hpos' in *.
    (* set the byte local *)
    eapply rt_trans.
    { apply set_rule with (j := 2%N)
        (locs := [num (cnt arg); num (cnt pos);
                  num (I32.repr (arg_byte_result operands (N.of_nat arg) (N.of_nat pos)))]).
      - simpl. lia.
      - rewrite Hres. reflexivity. }
    (* the byte is in range, so the comparison against 255 is false: no branch *)
    eapply rt_trans.
    { apply get_rule with (j := 2%N). reflexivity. }
    eapply rt_trans.
    { apply const_rule. }
    eapply rt_trans.
    { apply relop_rule. }
    rewrite Hres.
    (* the byte is in range, so the unsigned comparison against 255 is false *)
    assert (Hrange : wasm_bool (app_relop (Relop_i (ROI_gt SX_U))
                                 (VAL_int32 (I32.repr (Z.of_N (Byte.to_N bb))))
                                 (VAL_int32 (I32.repr 255))) = I32.zero).
    { exact (byte_in_range bb). }
    rewrite Hrange.
    eapply rt_trans; [apply br_if_false_rule |].
    (* the write: the byte goes to stdout *)
    eapply rt_trans.
    { apply get_rule with (j := 2%N). reflexivity. }
    eapply rt_trans.
    { apply (call_root_write_run stdout); [reflexivity |].
      split; [exact Hgood2 |]. split; [exact Hwred |]. exact Hwstdout. }
    eapply rt_trans.
    { apply drop_rule. }
    (* the position advances *)
    eapply rt_trans.
    { apply get_rule with (j := 1%N); reflexivity. }
    eapply rt_trans.
    { apply const_rule. }
    eapply rt_trans.
    { apply add_rule. }
    (* set the position local *)
    eapply rt_trans.
    { apply set_rule with (j := 1%N)
        (locs := [num (cnt arg); num (cnt (S pos)); num (byte_word bb)]).
      - simpl. lia.
      - rewrite cnt_succ. reflexivity. }
    (* the code is now just the br 0, back to the loop's head *)
    apply rt_refl.
Qed.




(* The comparisons the echo loop makes on the count and the index. *)

(* The comparisons the echo loop makes on the count and the index.

   The loop's exit test is i32.ge_u on the index against the count, and the
   separator's test is i32.eqz on the index. Both are stated on the counts
   the frame holds, so the arithmetic facts are the same shape as uniq's. *)

(* The unsigned comparison of two counts. *)
Lemma ltu_cnt m n : small m -> small n -> I32.ltu (cnt m) (cnt n) = Nat.ltb m n.
Proof.
  intros Hm Hn. unfold I32.ltu. rewrite !unsigned_cnt by assumption.
  destruct (Coqlib.zlt (Z.of_nat m) (Z.of_nat n)); destruct (Nat.ltb_spec m n); lia.
Qed.

(* The equality of two counts. *)
Lemma eq_cnt m n : small m -> small n -> I32.eq (cnt m) (cnt n) = Nat.eqb m n.
Proof.
  intros Hm Hn. unfold I32.eq. rewrite !unsigned_cnt by assumption.
  destruct (Coqlib.zeq (Z.of_nat m) (Z.of_nat n)); destruct (Nat.eqb_spec m n); lia.
Qed.

(* i32.eqz is the comparison against zero. *)
Lemma int_eqz_eq (c : I32.int) : app_testop_i i32m TO_eqz c = I32.eq I32.zero c.
Proof. reflexivity. Qed.

Lemma small_zero : small 0.
Proof. unfold small. lia. Qed.

(* i32.eqz on the index: zero exactly when the index is zero. *)
Lemma eqz_cnt n : small n ->
  app_testop_i i32m TO_eqz (cnt n) = Nat.eqb n 0.
Proof.
  intros Hn. rewrite int_eqz_eq.
  replace I32.zero with (cnt 0) by reflexivity.
  rewrite (eq_cnt 0 n small_zero Hn).
  apply Nat.eqb_sym.
Qed.

(* i32.ge_u on the index against the count: at least when the index has
   reached the count. *)
Lemma ge_u_cnt m n : small m -> small n ->
  app_relop (Relop_i (ROI_ge SX_U)) (VAL_int32 (cnt m)) (VAL_int32 (cnt n)) = Nat.leb n m.
Proof.
  intros Hm Hn. unfold app_relop, app_relop_i. simpl.
  rewrite (ltu_cnt m n Hm Hn).
  destruct (Nat.ltb_spec m n); destruct (Nat.leb_spec n m); lia.
Qed.

(* The bytes echo writes for a suffix of the operand list, given that a
   separator precedes it. The separator is written BEFORE the first operand
   of the suffix except when the suffix is the whole list. *)
Fixpoint echo_written (sep : bool) (ops : list (list Byte.byte)) : list Byte.byte :=
  match ops with
  | [] => []
  | o :: r => (if sep then [] else [Byte.x20]) ++ o ++ echo_written false r
  end.


(* One operand and the rest, in the shape the byte equation uses. *)
Lemma echo_bytes_cons (sep : bool) (o : list Byte.byte) (r : list (list Byte.byte)) :
  echo_written sep (o :: r) = (if sep then [] else [Byte.x20]) ++ o ++ echo_written false r.
Proof. reflexivity. Qed.

(* echo_written agrees with the contract's join_operands, up to the separator
   that precedes the suffix. *)
Lemma echo_bytes_sep (ops : list (list Byte.byte)) :
  echo_written false ops = (match ops with [] => [] | _ => Byte.x20 :: join_operands ops end).
Proof.
  induction ops as [| o r IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma echo_bytes_join (ops : list (list Byte.byte)) :
  echo_written true ops = join_operands ops.
Proof.
  induction ops as [| o r IH]; simpl.
  - reflexivity.
  - rewrite echo_bytes_sep. reflexivity.
Qed.


(* --- the separator's conditional --- *)

(* The if/else rules, in the run_code shape. uniq has the same pair. *)
Lemma if_true_rule q f stack c b1 b2 rest :
  c <> Wasm_int.int_zero i32m ->
  reduce_trans (at_code q f (run_code (num c :: stack) (BI_if empty_block b1 b2 :: rest)))
               (at_code q f (run_code stack (BI_block empty_block b1 :: rest))).
Proof.
  intro Hc. apply rt_step. unfold run_code at 1. rewrite v_to_e_list_snoc, <- List.app_assoc.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num c); AI_basic (BI_if empty_block b1 b2)])
    (es' := [AI_basic (BI_block empty_block b1)]).
  - apply r_simple, rs_if_true. exact Hc.
  - reflexivity.
  - reflexivity.
Qed.

Lemma if_false_rule q f stack b1 b2 rest :
  reduce_trans (at_code q f (run_code (num I32.zero :: stack) (BI_if empty_block b1 b2 :: rest)))
               (at_code q f (run_code stack (BI_block empty_block b2 :: rest))).
Proof.
  apply rt_step. unfold run_code at 1. rewrite v_to_e_list_snoc, <- List.app_assoc.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num I32.zero); AI_basic (BI_if empty_block b1 b2)])
    (es' := [AI_basic (BI_block empty_block b2)]).
  - apply r_simple, rs_if_false. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(* Entering a block whose body reduces to nothing, and continuing after it. *)
Lemma block_rule q q' f f' stack body rest :
  reduce_trans (at_code q f (to_e_list body)) (at_code q' f' []) ->
  reduce_trans (at_code q f (run_code stack (BI_block empty_block body :: rest)))
               (at_code q' f' (run_code stack rest)).
Proof.
  intro Hbody.
  set (hole := LH_rec (rev stack) 0 [] (LH_base [] []) (to_e_list rest) : lholed 1).
  eapply step_then.
  { eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
      (es := [AI_basic (BI_block empty_block body)]).
    - eapply r_block with (vs := []) (t1s := []) (t2s := []); reflexivity.
    - reflexivity.
    - reflexivity. }
  eapply rt_trans.
  { pose proof (lift_hole hole _ _ _ _ _ _ Hbody) as H.
    simpl in H. rewrite List.app_nil_r in H. exact H. }
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [AI_label 0 [] []]) (es' := []).
  - apply r_simple, rs_label_const. reflexivity.
  - reflexivity.
  - unfold run_code. reflexivity.
Qed.


(* The code of a frame, written as an instruction list rather than a value
   stack plus code. *)
Lemma body_start q f code finish :
  reduce_trans (at_code q f (run_code [] code)) finish ->
  reduce_trans (at_code q f (to_e_list code)) finish.
Proof. exact (fun H => H). Qed.


(* The space, as the value the write call takes. *)
Lemma space_value : num (I32.repr 32) = byte_value Byte.x20.
Proof. reflexivity. Qed.


(* The space is written and dropped, and the code continues. *)
Lemma write_space_run (stdout : host_state -> list Byte.byte)
    (ready : machine -> Prop)
    q q1 f
    (Hinst : f_inst f = echo_inst)
    (Hwrite : write_event stdout q Byte.x20 q1) :
  reduce_trans
    (at_code q f (run_code [num (I32.repr 32)] (BI_call 2%N :: BI_drop :: nil)))
    (at_code q1 f (run_code [] nil)).
Proof.
  unfold write_event in Hwrite.
  destruct Hwrite as [Hgood Hwcall].
  destruct Hwcall as [Hwred Hwstdout].
  eapply rt_trans.
  { apply (call_root_write_run_code stdout q q1 f Byte.x20 (BI_drop :: nil)); [exact Hinst |].
    split; [exact Hgood |]. split; [exact Hwred |]. exact Hwstdout. }
  apply drop_rule.
Qed.


(* A true boolean is not zero. *)
Lemma bool_nonzero : wasm_bool true <> Wasm_int.int_zero i32m.
Proof. intro Heq. apply (f_equal I32.unsigned) in Heq. discriminate. Qed.


(* Skipping past the end of a list leaves nothing. *)
Lemma skipn_length_nil (l : list Byte.byte) : List.skipn (List.length l) l = [].
Proof. induction l as [| x l IH]; simpl; [reflexivity | exact IH]. Qed.

(* --- the separator, as one reduction --- *)

(* The separator writes a space before every operand but the first.

   The index is local 1 of echo's frame. The conditional is i32.eqz on the
   index: zero means the first operand, which gets no space.

   The value stack is empty and the code after the conditional is `code`. The
   two cases -- index zero and index not zero -- land in different places,
   because the zero case writes no space, so this lemma is for the
   non-zero case; the zero case is `sep_runs_zero` below. *)
Lemma sep_runs (stdout : host_state -> list Byte.byte)
    (ready : machine -> Prop)
    q f (n : nat) code
    (Hinst : f_inst f = echo_inst)
    (Hready : ready q) :
  n <> 0 ->
  small n ->
  write_model stdout ready ->
  exists q1,
    ready q1 /\
    stdout (fst q1) = stdout (fst q) ++ [Byte.x20] /\
    reduce_trans
      (at_code q f (run_code [num (cnt n)] (BI_testop T_i32 TO_eqz :: BI_if empty_block []
                 [ literal 32; BI_call 2%N; BI_drop ] :: code)))
      (at_code q1 f (run_code [] code)).
Proof.
  intros Hn Hsmall Hwrites.
  (* the host writes the space *)
  destruct (Hwrites q Byte.x20 Hready) as [q1 [Hready1 Hwrite]].
  unfold write_event in Hwrite.
  destruct Hwrite as [Hgood Hwcall].
  destruct Hwcall as [Hwred Hwstdout].
  exists q1. split; [exact Hready1 |].
  split; [exact Hwstdout |].
  (* the eqz: zero exactly when n = 0 *)
  eapply rt_trans.
  { apply (local_step q f [] [num (cnt n)] [BI_testop T_i32 TO_eqz]
        (BI_if empty_block [] [ literal 32; BI_call 2%N; BI_drop ] :: code) q f
        [num (wasm_bool (app_testop_i i32m TO_eqz (cnt n)))]).
    apply r_simple, rs_testop_i32. }
  (* the boolean on the stack is wasm_bool (Nat.eqb n 0), and n <> 0, so it is
     wasm_bool false = I32.zero: the else branch. *)
  assert (Hzero : num (wasm_bool (app_testop_i i32m TO_eqz (cnt n))) = num I32.zero).
  { rewrite (eqz_cnt n Hsmall).
    apply Nat.eqb_neq in Hn. rewrite Hn.
    unfold wasm_bool. reflexivity. }
  rewrite Hzero. simpl.
  (* n <> 0, so the boolean is false and we take the else branch *)
  eapply rt_trans.
  { apply if_false_rule. }
  (* the else branch: write the space *)
  eapply rt_trans.
  { apply block_rule.
    apply body_start. unfold literal.
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans.
    { apply (write_space_run stdout ready q q1 f); [exact Hinst |].
      split; [exact Hgood |]. split; [exact Hwred |]. exact Hwstdout. }
    apply rt_refl. }
  apply rt_refl.
Qed.

(* The first operand gets no space: the conditional takes the empty branch. *)
Lemma sep_runs_zero (stdout : host_state -> list Byte.byte)
    (ready : machine -> Prop)
    q f code
    (Hready : ready q) :
  small 0 ->
  reduce_trans
    (at_code q f (run_code [num (cnt 0)] (BI_testop T_i32 TO_eqz :: BI_if empty_block []
               [ literal 32; BI_call 2%N; BI_drop ] :: code)))
    (at_code q f (run_code [] code)).
Proof.
  intro Hsmall.
  eapply rt_trans.
  { apply (local_step q f [] [num (cnt 0)] [BI_testop T_i32 TO_eqz]
        (BI_if empty_block [] [ literal 32; BI_call 2%N; BI_drop ] :: code) q f
        [num (wasm_bool (app_testop_i i32m TO_eqz (cnt 0)))]).
    apply r_simple, rs_testop_i32. }
  (* the boolean on the stack is wasm_bool (Nat.eqb 0 0) = wasm_bool true: the
     then branch, which is empty. *)
  assert (Htrue : num (wasm_bool (app_testop_i i32m TO_eqz (cnt 0))) = num (wasm_bool true)).
  { rewrite (eqz_cnt 0 Hsmall). unfold wasm_bool. reflexivity. }
  rewrite Htrue. simpl.
  eapply rt_trans.
  { apply if_true_rule. exact bool_nonzero. }
  apply block_rule. apply rt_refl.
Qed.




Definition echo_within_wrapper (caller : frame) (arity : nat)
    (c : host_state * store_record * frame * list administrative_instruction)
    : host_state * store_record * frame * list administrative_instruction :=
  let '(hs, s, f, code) := c in
  (hs, s, caller, [AI_frame arity f [AI_label arity [] code]]).

Lemma echo_lift_into_wrapper caller arity start finish :
  reduce_trans start finish ->
  reduce_trans (echo_within_wrapper caller arity start) (echo_within_wrapper caller arity finish).
Proof.
  intro Hrun; induction Hrun.
  - apply rt_step.
    destruct x as [[[hs s] f] es], y as [[[hs' s'] f'] es']; simpl in *.
    apply r_frame.
    eapply r_label with (lh := LH_rec [] arity [] (LH_base [] []) []).
    + exact H.
    + simpl; now rewrite List.app_nil_r.
    + simpl; now rewrite List.app_nil_r.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

(* Run a function body inside the frame and label that invocation creates,
   then return its results to the caller. *)
Lemma invoke_native q q' caller a inst type_index locals code ts1 ts2 args defaults
    results final :
  lookup_N (s_funcs (snd q)) a =
    Some (FC_func_native (Tf ts1 ts2) inst (Build_module_func type_index locals code)) ->
  List.length args = List.length ts1 ->
  default_vals locals = Some defaults ->
  List.length results = List.length ts2 ->
  const_list (v_to_e_list results) = true ->
  reduce_trans (at_code q (Build_frame (args ++ defaults) inst) (to_e_list code))
               (at_code q' final (v_to_e_list results)) ->
  reduce_trans (at_code q caller (invocation a args))
               (at_code q' caller (v_to_e_list results)).
Proof.
  intros Hentry Hargs Hdefaults Hlength Hconst Hbody.
  eapply step_then.
  - eapply r_invoke_native with (vs := args) (ts1 := ts1) (ts2 := ts2) (ts := locals)
      (defaults := defaults) (n := List.length args); try reflexivity; try eassumption.
    symmetry; exact Hargs.
  - eapply rt_trans with (y := echo_within_wrapper caller (List.length ts2)
        (at_code q' final (v_to_e_list results))).
    + exact (echo_lift_into_wrapper caller (List.length ts2) _ _ Hbody).
    + cbn [echo_within_wrapper at_code fst snd]. eapply step_then.
      * apply r_frame, r_simple, rs_label_const. exact Hconst.
      * apply rt_step, r_simple, rs_local_const.
        -- exact Hconst.
        -- unfold v_to_e_list. now rewrite List.length_map.
Qed.

(* write_operand's body, run in the callee's frame [arg; pos; byte], is the
   loop's label: that is what enter_wo is. *)



(* write_operand's body, run in the callee's frame, is the loop's label. *)
Lemma write_operand_body_run (q : machine) (arg : nat) :
  reduce_trans
    (at_code q (Build_frame ([num (cnt arg)] ++ [num I32.zero; num I32.zero]) echo_inst)
               (to_e_list write_operand_body))
    (at_code q (Build_frame ([num (cnt arg)] ++ [num I32.zero; num I32.zero]) echo_inst)
               enter_wo).
Proof.
  apply rt_step.
  eapply r_label with (lh := LH_base [] []).
  - eapply r_block with (tb := empty_block) (vs := []) (t1s := []) (t2s := []); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(* --- the call to write_operand --- *)

(* The store entry for write_operand, given the linking. *)
Lemma echo_own_operand (s : store_record) (inst : moduleinst) :
  linked s echo_module inst (echo_imports root_count root_byte root_write) ->
  exists own_operand,
    lookup_N (s_funcs s) own_operand =
      Some (FC_func_native operand_type inst write_operand_code).
Proof.
  intro Hlink.
  destruct (echo_linked_shape s inst root_count root_byte root_write Hlink)
    as [a [b [c [Hfuncs [Ha _]]]]].
  exists a. exact Ha.
Qed.

(* The call to write_operand, which is the module's own function at index 3.

   write_operand takes the operand's index and writes that operand's bytes to
   stdout, until root's argument interface answers -1 at the end of it. Its
   frame is the argument followed by its two locals, so the call runs in a
   fresh frame [arg; pos; byte] with pos and byte zero.

   The bytes written are the operand's bytes from `pos` onwards, and the
   call returns in a frame whose position is the operand's length. *)
Lemma write_operand_call (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte)) (ready : machine -> Prop)
    q f (arg : nat) (op : list Byte.byte) code
    (Hinst : f_inst f = echo_inst)
    (Hready : ready q)
    (Hg : echo_good q)
    (Hnth : nth_error operands arg = Some op)
    (Haddr : addressable operands)
    (Hbytes : byte_model stdout operands ready)
    (Hwrites : write_model stdout ready) :
  exists q1,
    ready q1 /\
    stdout (fst q1) = stdout (fst q) ++ op /\
    reduce_trans
      (at_code q f (run_code [num (cnt arg)] (BI_call 3%N :: code)))
      (at_code q1 f
        (run_code [] code)).
Proof.
  intros.
  (* the store entry for write_operand, and its place in the instance *)
  destruct (echo_linked_shape (snd q) echo_inst root_count root_byte root_write (proj2 Hg))
    as [oa [ob [oc [Hfuncs [Ha [_ _]]]]]].
  (* what write_operand does, for this operand *)
  assert (Hk : 0 + List.length op = List.length op) by lia.
  (* wo_runs' frame is [arg; pos; byte] with the position at 0 and the byte at
     zero; that is the callee's frame *)
  assert (Hframe : Build_frame ([num (cnt arg)] ++ [num I32.zero; num I32.zero]) echo_inst
                  = Build_frame [num (cnt arg); num (cnt 0); num I32.zero] echo_inst)
    by reflexivity.
  destruct (wo_runs stdout operands ready arg op Hnth Haddr
              (List.length op) 0 I32.zero q Hk Hready Hbytes Hwrites)
    as [q1 [b1 [Hready1 [Hout1 Hrun1]]]].
  exists q1. split; [exact Hready1 |].
  split.
  { (* the operand is written whole: skipn past its end is empty *)
    (* wo_runs says stdout q1 = stdout q ++ skipn (length op) op, and skipping
       past the end of the operand leaves nothing, so stdout q1 = stdout q.
       The goal wants stdout q ++ op = stdout q1, and op is the whole operand. *)
    (* wo_runs gives stdout q1 = stdout q ++ skipn 0 op = stdout q ++ op *)
    change (stdout (fst q1) = stdout (fst q) ++ op) in Hout1.
    exact Hout1. }
  (* the call itself *)
  assert (Hlookup : lookup_N (inst_funcs (f_inst f)) 3%N = Some oa).
  { rewrite Hinst, Hfuncs. reflexivity. }
  (* write_operand is the module's own function at index 3 of its own function
     space as well: the imports are 0, 1 and 2. *)
  eapply rt_trans.
  { apply (call_rule q q1 f [] 3%N oa [num (cnt arg)] [] code).
    - exact Hlookup.
    - (* the call itself is the invoke_native below *)
      apply (invoke_native q q1 f oa echo_inst 3%N
               [T_num T_i32; T_num T_i32] write_operand_body
               [T_num T_i32] []
               [num (cnt arg)] [num I32.zero; num I32.zero] []
               (Build_frame [num (cnt arg); num (cnt (List.length op)); num b1] echo_inst));
        try reflexivity.
      - exact Ha.
       - (* the body: the block around write_operand's loop. It runs in the
            callee's frame, whose byte local starts at zero, and lands on the
            loop's label, which is enter_wo; wo_runs then says what the loop
            writes. *)
         eapply rt_trans.
         { apply (write_operand_body_run q arg). }
         (* the frame wo_runs uses is the callee's frame, written flat *)
         change (reduce_trans
                   (at_code q (Build_frame [num (cnt arg); num (cnt 0); num I32.zero] echo_inst)
                              enter_wo)
                   (at_code q1 (Build_frame [num (cnt arg); num (cnt (List.length op)); num b1] echo_inst) [])).
         exact Hrun1.
      }
  apply rt_refl.
Qed.





(* --- the exit, and the LF that follows it --- *)

(* The LF, as the value the write call takes. *)
Lemma lf_value : num (I32.repr 10) = byte_value Byte.x0a.
Proof. reflexivity. Qed.

(* The LF is written and dropped, and the code continues. *)
Lemma write_lf_run (stdout : host_state -> list Byte.byte)
    (ready : machine -> Prop)
    q q1 f
    (Hinst : f_inst f = echo_inst)
    (Hwrite : write_event stdout q Byte.x0a q1) :
  reduce_trans
    (at_code q f (run_code [num (I32.repr 10)] (BI_call 2%N :: BI_drop :: nil)))
    (at_code q1 f (run_code [] nil)).
Proof.
  unfold write_event in Hwrite.
  destruct Hwrite as [Hgood Hwcall].
  unfold write_call in Hwcall.
  destruct Hwcall as [Hwred Hwstdout].
  eapply rt_trans.
  { apply (call_root_write_run_code stdout q q1 f Byte.x0a (BI_drop :: nil)); [exact Hinst |].
    split; [exact Hgood |]. split; [exact Hwred |]. exact Hwstdout. }
  apply drop_rule.
Qed.

(* The loop is left when the index has reached the count. The branch out of
   the loop lands on the LF write, which is what the block's continuation is. *)
Lemma echo_exit_rest q f rest :
  reduce_trans (at_code q f (in_echo (run_code [] (BI_br 1%N :: rest)))) (at_code q f (to_e_list echo_tail)).
Proof.
  apply rt_step.
  eapply r_label with (lh := LH_base [] (to_e_list echo_tail)).
  - apply r_simple.
    eapply rs_br with (vs := []) (i := 1)
      (lh := LH_rec [] 0 [AI_basic echo_loop] (LH_base [] (to_e_list rest ++ [])) []); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.


(* --- the separator, for any index --- *)

(* The separator writes a space before every operand but the first. The
   conditional is i32.eqz on the index, so the index decides. This is
   sep_runs and sep_runs_zero in one statement. *)
Lemma sep_run (stdout : host_state -> list Byte.byte)
    (ready : machine -> Prop)
    q f (n : nat) code
    (Hinst : f_inst f = echo_inst)
    (Hready : ready q) :
  small n ->
  write_model stdout ready ->
  exists q1,
    ready q1 /\
    stdout (fst q1) = stdout (fst q) ++ (if Nat.eqb n 0 then [] else [Byte.x20]) /\
    reduce_trans
      (at_code q f (run_code [num (cnt n)]
                 (BI_testop T_i32 TO_eqz :: BI_if empty_block []
                    [ literal 32; BI_call 2%N; BI_drop ] :: code)))
      (at_code q1 f (run_code [] code)).
Proof.
  intros Hsmall Hwrites.
  destruct (Nat.eq_dec n 0) as [Hn|Hn].
  - subst n.
    assert (Hred : reduce_trans
              (at_code q f (run_code [num (cnt 0)] (BI_testop T_i32 TO_eqz :: BI_if empty_block []
                         [ literal 32; BI_call 2%N; BI_drop ] :: code)))
              (at_code q f (run_code [] code))).
    { apply (sep_runs_zero stdout ready q f code Hready). exact Hsmall. }
    exists q. split; [exact Hready|]. split; [rewrite app_nil_r; reflexivity|exact Hred].
  - destruct (sep_runs stdout ready q f n code Hinst Hready Hn Hsmall Hwrites)
      as [q1 [Hready1 [Hout Hred]]].
    exists q1. split; [exact Hready1|]. split.
    { assert (Heq : Nat.eqb n 0 = false) by (apply Nat.eqb_neq; exact Hn).
      rewrite Heq. simpl. exact Hout. }
    exact Hred.
Qed.

(* --- the operand list, from a suffix --- *)

(* The operand at the position a suffix starts at. *)
Lemma skipn_nth_inv {A} (l : list A) (n : nat) (x : A) (r : list A) :
  List.skipn n l = x :: r -> nth_error l n = Some x.
Proof.
  revert l n x r.
  induction l as [| y l IH]; intros n x r H.
  - destruct n; simpl in H; discriminate.
  - destruct n as [| n].
    + simpl in H. injection H as Hy Hl. subst y. simpl. reflexivity.
    + simpl in H. simpl. apply IH with (x := x) (r := r). exact H.
Qed.

Lemma skipn_succ' {A} (n : nat) (l : list A) :
  List.skipn (S n) l = List.tl (List.skipn n l).
Proof.
  revert l n. induction l as [| x l IH]; intros n.
  - destruct n; reflexivity.
  - destruct n as [| n].
    + simpl. reflexivity.
    + simpl. exact (IH n).
Qed.

(* --- the loop of echo, over the operand list --- *)

(* echo writes every operand, separated by one space, and then LF.

   The loop's frame holds the count (local 0) and the operand index
   (local 1). The count is what root's arg_count answered, which is the
   number of operands; the index says how far along the loop is.

   The induction is over the operands still to write. At the index n the
   loop writes the separator (unless n is zero), then the operand at n,
   then advances the index; when no operands are left the loop leaves
   and the LF is written afterwards. *)
Lemma echo_loop_run (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte)) (ready : machine -> Prop)
    (Hlink : forall q, ready q -> echo_good q) :
  forall (ops : list (list Byte.byte)) (n : nat) q,
    List.length ops + n = List.length operands ->
    ops = List.skipn n operands ->
    ready q ->
    addressable operands ->
    byte_model stdout operands ready ->
    write_model stdout ready ->
    exists q',
      ready q' /\
      stdout (fst q') = stdout (fst q) ++ echo_written (Nat.eqb n 0) ops /\
      reduce_trans
        (at_code q (Build_frame [num (cnt (List.length operands)); num (cnt n)] echo_inst)
                   (in_echo (run_code [] echo_inner)))
        (at_code q' (Build_frame [num (cnt (List.length operands));
                               num (cnt (List.length operands))] echo_inst)
                   (to_e_list echo_tail)).
Proof.
  intros ops. induction ops as [| o ops' IH].
  - intros n q Hlen Hskip Hready Haddr Hbytes Hwrites.
    (* no operands left: the index has reached the count, so the loop leaves *)
    assert (Hn : n = List.length operands).
    { simpl in Hlen. lia. }
    subst n.
    destruct Haddr as [Hcnt _].
    assert (Hsmalllen : small (List.length operands)).
    { unfold small, i32_limit in *. lia. }
    exists q. split; [exact Hready|]. split.
    { rewrite app_nil_r. reflexivity. }
    eapply rt_trans with
      (y := at_code q (Build_frame [num (cnt (List.length operands));
                                 num (cnt (List.length operands))] echo_inst)
                 (in_echo (run_code [] (BI_br 1%N :: (sep_body ++ echo_tail2))))).
    { (* the body, up to the branch out of the loop *)
      unfold in_echo.
      apply lift_hole.
      (* the body is an append, so expose its head for the step rules *)
      change (reduce_trans
        (at_code q (Build_frame [num (cnt (List.length operands));
                                num (cnt (List.length operands))] echo_inst)
                   (run_code [] (BI_local_get 1%N :: (echo_test2 ++ sep_body ++ echo_tail2))))
        (at_code q (Build_frame [num (cnt (List.length operands));
                                num (cnt (List.length operands))] echo_inst)
                   (run_code [] (BI_br 1%N :: (sep_body ++ echo_tail2))))).
      eapply rt_trans.
      { apply get_rule with (j := 1%N). reflexivity. }
      eapply rt_trans.
      { apply get_rule with (j := 0%N). reflexivity. }
      eapply rt_trans.
      { apply relop_rule. }
      eapply rt_trans.
      { (* the index has reached the count: leave the loop *)
        rewrite (ge_u_cnt (List.length operands) (List.length operands)
                 Hsmalllen Hsmalllen).
        rewrite Nat.leb_refl. unfold wasm_bool. simpl.
        apply br_if_true_rule. }
      (* the code after the branch is the separator and the rest *)
      change (reduce_trans
        (at_code q (Build_frame [num (cnt (List.length operands));
                                num (cnt (List.length operands))] echo_inst)
                   (run_code [] (BI_br 1%N :: (sep_body ++ echo_tail2))))
        (at_code q (Build_frame [num (cnt (List.length operands));
                                num (cnt (List.length operands))] echo_inst)
                   (run_code [] (BI_br 1%N :: (sep_body ++ echo_tail2))))).
      apply rt_refl.
    }
    { (* the branch out of the loop lands on the LF *)
      apply echo_exit_rest. }
  - intros n q Hlen Hskip Hready Haddr Hbytes Hwrites.
    (* the loop's frame: the count in local 0, the index in local 1 *)
    set (f := Build_frame [num (cnt (List.length operands)); num (cnt n)] echo_inst).
    assert (Hnlt : n < List.length operands).
    { simpl in Hlen. lia. }
    (* the operand at the index *)
    assert (Hskip1 : List.skipn n operands = o :: ops').
    { symmetry. exact Hskip. }
    assert (Hnth : nth_error operands n = Some o).
    { apply (skipn_nth_inv operands n o ops'). exact Hskip1. }
    (* the operands after it *)
    assert (Hskip' : ops' = List.skipn (S n) operands).
    { symmetry. rewrite skipn_succ'. rewrite Hskip1. reflexivity. }
    destruct Haddr as [Hcnt Hforall].
    assert (Hsmalllen : small (List.length operands)).
    { unfold small, i32_limit in *. lia. }
    assert (Hsmalln : small n).
    { unfold small. unfold small in Hsmalllen.
      (* the index is below the count, and the count is below the limit *)
      assert (Hlt : (Z.of_nat n < Z.of_nat (List.length operands))%Z) by lia.
      lia. }
    (* the separator *)
    destruct (sep_run stdout ready q f n (echo_oper1 ++ echo_oper3)
                (eq_refl : f_inst f = echo_inst) Hready Hsmalln Hwrites)
      as [q1 [Hready1 [Hsep Hredsep]]].
    (* the operand *)
    destruct (write_operand_call stdout operands ready q1 f n o (echo_oper3)
                (eq_refl : f_inst f = echo_inst) Hready1 (Hlink q1 Hready1)
                Hnth (conj Hcnt Hforall) Hbytes Hwrites)
      as [q2 [Hready2 [Hop Hredop]]].
    (* the rest of the loop *)
    assert (Hk : List.length ops' + S n = List.length operands).
    { simpl in Hlen. lia. }
    destruct (IH (S n) q2 Hk Hskip' Hready2 (conj Hcnt Hforall) Hbytes Hwrites)
      as [q3 [Hready3 [Hout3 Hrun3]]].
    exists q3. split; [exact Hready3|]. split.
    { (* the bytes *)
      rewrite Hout3, Hop, Hsep.
      (* the tail of the loop runs with the separator's own index *)
      assert (Hsn : Nat.eqb (S n) 0 = false) by (apply Nat.eqb_neq; lia).
      rewrite Hsn.
      rewrite echo_bytes_cons.
      (* the two sides differ only in where the appends associate *)
      rewrite !List.app_assoc.
      reflexivity. }
    (* the reduction *)
    eapply rt_trans with
      (y := at_code q2 (Build_frame [num (cnt (List.length operands));
                                  num (cnt (S n))] echo_inst)
                  (in_echo (run_code [] (BI_br 0%N :: nil))))
      (z := at_code q3 (Build_frame [num (cnt (List.length operands));
                                   num (cnt (List.length operands))] echo_inst)
                    (to_e_list echo_tail)).
    { (* the body, up to the branch back to the loop's head *)
      apply lift_hole.
      change (reduce_trans
        (at_code q (Build_frame [num (cnt (List.length operands));
                                num (cnt n)] echo_inst)
                   (run_code [] (BI_local_get 1%N :: (echo_test2 ++ sep_body ++ echo_tail2))))
        (at_code q2 (Build_frame [num (cnt (List.length operands));
                                 num (cnt (S n))] echo_inst)
                   (run_code [] (BI_br 0%N :: nil)))).
      eapply rt_trans.
      { apply get_rule with (j := 1%N). reflexivity. }
      eapply rt_trans.
      { apply get_rule with (j := 0%N). reflexivity. }
      eapply rt_trans.
      { apply relop_rule. }
      eapply rt_trans.
      { (* the index is below the count: stay in the loop *)
        rewrite (ge_u_cnt n (List.length operands) Hsmalln Hsmalllen).
        (* the count is above the index, so the comparison is false *)
        assert (Hleb : Nat.leb (List.length operands) n = false).
        { apply (proj2 (Nat.leb_gt (List.length operands) n)). exact Hnlt. }
        rewrite Hleb.
        unfold wasm_bool. simpl. apply br_if_false_rule. }
      eapply rt_trans.
      { (* the separator's index *)
        apply get_rule with (j := 1%N). reflexivity. }
      eapply rt_trans.
      { exact Hredsep. }
      eapply rt_trans.
      { (* the operand's index *)
        apply get_rule with (j := 1%N). reflexivity. }
      eapply rt_trans.
      { exact Hredop. }
      eapply rt_trans.
      { (* the index, to advance it *)
        apply get_rule with (j := 1%N). reflexivity. }
      eapply rt_trans.
      { apply const_rule. }
      eapply rt_trans.
      { apply add_rule. }
      eapply rt_trans.
      { apply set_rule with (j := 1%N)
          (locs := [num (cnt (List.length operands)); num (cnt (S n))]).
        - simpl. lia.
        - rewrite cnt_succ. reflexivity. }
      (* the frame's instance is the loop's own *)
      assert (Hf : f_inst f = echo_inst) by reflexivity.
      rewrite Hf.
      apply rt_refl.
    }
    { (* the back edge, then the loop's head, then the induction hypothesis *)
      eapply rt_trans with
        (y := at_code q2 (Build_frame [num (cnt (List.length operands));
                                    num (cnt (S n))] echo_inst)
                        (in_echo (run_code [] echo_inner)))
        (z := at_code q3 (Build_frame [num (cnt (List.length operands));
                                     num (cnt (List.length operands))] echo_inst)
                      (to_e_list echo_tail)).
      { eapply rt_trans with
          (y := at_code q2 (Build_frame [num (cnt (List.length operands));
                                       num (cnt (S n))] echo_inst)
                           enter_echo)
          (z := at_code q2 (Build_frame [num (cnt (List.length operands));
                                       num (cnt (S n))] echo_inst)
                      (in_echo (run_code [] echo_inner))).
        { (* the back edge: the loop's head again *)
          apply echo_repeat. }
        { (* the loop's head, unrolled *)
          apply echo_unroll. } }
      { exact Hrun3. } }
Qed.

(* --- the bridge: the contract's host model, in the proof's shape --- *)

(* The contract's linking hypothesis, read as the proof's `echo_good`: for a
   ready state, both instances are linked in its store. *)
Lemma echo_good_of_linked (ready : machine -> Prop)
    (Hlinked : forall q, ready q ->
       echo_linked root_module echo_module root_inst echo_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_count root_byte root_write q) :
  forall q, ready q -> echo_good q.
Proof.
  intros q Hq. unfold echo_good. exact (Hlinked q Hq).
Qed.

(* The contract's host model answers a byte call from any ready state, and
   the answer is the contract's own `byte_call`. The proof's byte model
   wants that same answer, with the linking fact added. *)
Lemma echo_byte_model_of_host_model
    (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte))
    (ready : machine -> Prop)
    (Hgood : forall q, ready q -> echo_good q)
    (Hmodel : host_model stdout operands adapter_count adapter_byte adapter_write ready) :
  byte_model stdout operands ready.
Proof.
  unfold byte_model.
  intros q index position Hq.
  destruct Hmodel as [_ [Hbyte _]].
  destruct (Hbyte q index position Hq) as [q' [Hq' Hcall]].
  exists q'. split; [exact Hq' |].
  split; [exact (Hgood q Hq) | exact Hcall].
Qed.

(* The same, for a write. *)
Lemma echo_write_model_of_host_model
    (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte))
    (ready : machine -> Prop)
    (Hgood : forall q, ready q -> echo_good q)
    (Hmodel : host_model stdout operands adapter_count adapter_byte adapter_write ready) :
  write_model stdout ready.
Proof.
  unfold write_model.
  intros q b Hq.
  destruct Hmodel as [_ [_ Hwrite]].
  destruct (Hwrite q b Hq) as [q' [Hq' Hcall]].
  exists q'. split; [exact Hq' |].
  split; [exact (Hgood q Hq) | exact Hcall].
Qed.

(* The same, for the argument-count call: from a ready state, the host
   answers with the number of operands and stays ready. *)
Lemma echo_count_event_of_host_model
    (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte))
    (ready : machine -> Prop)
    (Hgood : forall q, ready q -> echo_good q)
    (Hmodel : host_model stdout operands adapter_count adapter_byte adapter_write ready) :
  forall q, ready q -> exists q', ready q' /\ count_event stdout operands q q'.
Proof.
  intros q Hq.
  destruct Hmodel as [Hcount _].
  destruct (Hcount q Hq) as [q' [Hq' Hcall]].
  exists q'. split; [exact Hq' |].
  split; [exact (Hgood q Hq) | exact Hcall].
Qed.

(* The bridge, in the shape the statement uses it: the contract's linking
   hypothesis and its host model give the proof's byte and write models.
   This is what discharges the `byte_model` and `write_model` hypotheses
   the loop and the separator take. *)
Lemma echo_models_of_contract
    (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte))
    (ready : machine -> Prop)
    (Hlinked : forall q, ready q ->
       echo_linked root_module echo_module root_inst echo_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_count root_byte root_write q)
    (Hmodel : host_model stdout operands adapter_count adapter_byte adapter_write ready) :
  byte_model stdout operands ready /\ write_model stdout ready.
Proof.
  split.
  - apply (echo_byte_model_of_host_model stdout operands ready
             (echo_good_of_linked ready Hlinked) Hmodel).
  - apply (echo_write_model_of_host_model stdout operands ready
             (echo_good_of_linked ready Hlinked) Hmodel).
Qed.



(* --- the block/loop entry --- *)

Definition lh_push (vs : list value) (es : list administrative_instruction) {k}
    (h : lholed k) : lholed k :=
  match h in lholed k return lholed k with
  | LH_base vs' es' => LH_base (vs ++ vs') (es' ++ es)
  | LH_rec _ vs' n es0 h' es' => LH_rec (vs ++ vs') n es0 h' (es' ++ es)
  end.

(* The context `outer` with `inner` in its hole. *)
Fixpoint lh_compose {k1} (outer : lholed k1) {k2} (inner : lholed k2) {struct outer}
  : lholed (k1 + k2) :=
  match outer in lholed k1 return lholed (k1 + k2) with
  | LH_base vs es => lh_push vs es inner
  | LH_rec _ vs n es h es' => LH_rec vs n es (lh_compose h inner) es'
  end.

Lemma lfill_compose {k1} (outer : lholed k1) {k2} (inner : lholed k2) es :
  lfill (lh_compose outer inner) es = lfill outer (lfill inner es).
Proof.
  induction outer as [vs es' | k vs n es0 h IH es'].
  - destruct inner as [vs' es'' | k' vs' n' es0' h' es''];
      cbn [lh_compose lh_push lfill]; rewrite v_to_e_list_app, <- !List.app_assoc;
      reflexivity.
  - cbn [lh_compose lfill]. rewrite IH. reflexivity.
Qed.

Lemma lfill_one vs m es body rest :
  lfill (LH_rec vs m es (LH_base [] []) rest) body = v_to_e_list vs ++ AI_label m es body :: rest.
Proof. cbn. now rewrite List.app_nil_r. Qed.


Lemma run_code_split vs stack i rest :
  run_code (rev vs ++ stack) (i :: rest)
  = v_to_e_list (rev stack) ++ (v_to_e_list vs ++ [AI_basic i]) ++ to_e_list rest.
Proof.
  unfold run_code. rewrite rev_app_distr, rev_involutive, v_to_e_list_app.
  cbn [to_e_list List.map]. rewrite <- !List.app_assoc. reflexivity.
Qed.

Lemma run_code_values vs stack rest :
  run_code (rev vs ++ stack) rest = v_to_e_list (rev stack) ++ v_to_e_list vs ++ to_e_list rest.
Proof.
  unfold run_code. rewrite rev_app_distr, rev_involutive, v_to_e_list_app, List.app_assoc.
  reflexivity.
Qed.

(* The block's hole: the code after the block is the continuation. *)
Definition echo_block_hole stack m rest : lholed 1 :=
  LH_rec (rev stack) m [] (LH_base [] []) (to_e_list rest).

(* The loop's hole: the body, and the back edge as the continuation. *)
Definition echo_loop_hole' stack tb body rest : lholed 1 :=
  LH_rec (rev stack) 0 [AI_basic (BI_loop tb body)] (LH_base [] []) (to_e_list rest).

(* Stepping into a block puts a label around the block's body. *)
Lemma echo_block_rule {k} (h : lholed k) q f stack tb ts es rest :
  expand (f_inst f) tb = Some (Tf [] ts) ->
  reduce_trans (at_code q f (lfill h (run_code stack (BI_block tb es :: rest))))
    (at_code q f (lfill (lh_compose h (echo_block_hole stack (List.length ts) rest))
                    (run_code [] es))).
Proof.
  intro Htb. rewrite lfill_compose. apply lift_hole.
  unfold echo_block_hole. rewrite lfill_one.
  change stack with (rev [] ++ stack) at 1. rewrite run_code_split.
  apply one_step. eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
  1: eapply r_block with (vs := []); [exact Htb | ..].
  all: reflexivity.
Qed.

(* Stepping into a loop puts a label around the loop's body. *)
Lemma echo_loop_rule {k} (h : lholed k) q f stack tb body rest :
  expand (f_inst f) tb = Some (Tf [] []) ->
  reduce_trans (at_code q f (lfill h (run_code stack (BI_loop tb body :: rest))))
    (at_code q f (lfill (lh_compose h (echo_loop_hole' stack tb body rest))
                    (run_code [] body))).
Proof.
  intro Htb. rewrite lfill_compose. apply lift_hole.
  unfold echo_loop_hole'. rewrite lfill_one.
  change stack with (rev [] ++ stack) at 1. rewrite run_code_split.
  apply one_step. eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
  1: eapply r_loop with (vs := []) (tb := tb) (t1s := []) (t2s := []); [exact Htb | ..].
  all: reflexivity.
Qed.

(* --- entering the block that holds the loop --- *)

(* The block holds one instruction, the loop. Stepping into the block and
   then into the loop gives the two nested labels that the loop's hole
   describes: the block's label, then the loop's, with the code after the
   block as the continuation. *)
Lemma echo_enter_block q f :
  reduce_trans
    (at_code q f (run_code [] (BI_block empty_block [echo_loop] :: echo_tail)))
    (at_code q f (in_echo (run_code [] echo_inner))).
Proof.
  (* Step into the block, then into the loop. Each step wraps the code that
     follows in a label, so the two labels together are the loop's hole. *)
  eapply rt_trans with
    (y := at_code q f (lfill (lh_compose (LH_base [] [])
                                        (echo_block_hole [] 0 echo_tail))
                            (run_code [] [echo_loop]))).
  { (* into the block *)
    apply (echo_block_rule (LH_base [] []) q f [] empty_block []
             [echo_loop] echo_tail).
    reflexivity. }
  { (* into the loop *)
    change (reduce_trans
      (at_code q f (lfill (lh_compose (LH_base [] [])
                                      (echo_block_hole [] 0 echo_tail))
                      (run_code [] [echo_loop])))
      (at_code q f (in_echo (run_code [] echo_inner)))).
    cbn [lh_compose lh_push].
    exact (echo_loop_rule (echo_block_hole [] 0 echo_tail)
             q f [] empty_block echo_inner nil eq_refl). }
Qed.


Lemma echo_runs (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte)) (ready : machine -> Prop)
    (Hlink : forall q, ready q -> echo_good q) :
  forall q,
    ready q ->
    addressable operands ->
    byte_model stdout operands ready ->
    write_model stdout ready ->
    (exists q1, ready q1 /\ count_event stdout operands q q1) ->
    exists q2,
      ready q2 /\
      stdout (fst q2) = stdout (fst q) ++ echo_written true operands ++ [Byte.x0a] /\
      reduce_trans
        (at_code q (Build_frame [num I32.zero; num I32.zero] echo_inst)
                   (run_code [] (BI_call 0%N ::
                     (BI_local_set 0%N :: BI_block empty_block [echo_loop] ::
                      (literal 10) :: BI_call 2%N :: BI_drop :: nil))))
        (at_code q2 (Build_frame [num (cnt (List.length operands));
                                 num (cnt (List.length operands))] echo_inst) []).



Proof.
  intros q Hready Haddr Hbytes Hwrites Hcount.
  (* the count event: the host answers the argument-count call *)
  destruct Hcount as [q1 [Hready1 Hcount]].
  unfold count_event in Hcount.
  destruct Hcount as [Hgood Hccall].
  (* the count is the length of the operand list *)
  assert (Hcnt : num (I32.repr (arg_count_result operands))
                 = num (cnt (List.length operands))).
  { unfold arg_count_result. unfold cnt. reflexivity. }
  (* the count call, in the frame echo starts in *)
  assert (Hredcount : reduce_trans
            (at_code q (Build_frame [num I32.zero; num I32.zero] echo_inst)
                       (run_code [] (BI_call 0%N ::
                           (BI_local_set 0%N ::
                            BI_block empty_block [echo_loop] ::
                            (literal 10) :: BI_call 2%N :: BI_drop :: nil))))
            (at_code q1 (Build_frame [num I32.zero; num I32.zero] echo_inst)
                       (run_code (num (I32.repr (arg_count_result operands)) :: nil)
                           (BI_local_set 0%N ::
                            BI_block empty_block [echo_loop] ::
                            (literal 10) :: BI_call 2%N :: BI_drop :: nil)))).
  { apply (call_root_count_run stdout operands q q1
             (Build_frame [num I32.zero; num I32.zero] echo_inst)
             (BI_local_set 0%N ::
              BI_block empty_block [echo_loop] ::
              (literal 10) :: BI_call 2%N :: BI_drop :: nil)
             (eq_refl : f_inst (Build_frame [num I32.zero; num I32.zero] echo_inst) = echo_inst)
             (conj Hgood Hccall)). }
  (* the loop, from the index 0 to the end of the operand list *)
  assert (Hloop : exists q2,
            ready q2 /\
            stdout (fst q2) = stdout (fst q1) ++ echo_written true operands /\
            reduce_trans
              (at_code q1 (Build_frame [num (cnt (List.length operands)); num (cnt 0)] echo_inst)
                         (in_echo (run_code [] echo_inner)))
              (at_code q2 (Build_frame [num (cnt (List.length operands));
                                       num (cnt (List.length operands))] echo_inst)
                         (to_e_list echo_tail))).
  { destruct (echo_loop_run stdout operands ready Hlink operands 0 q1) as [q2 [Hr [Ho Hred]]].
    - simpl. lia.
    - reflexivity.
    - exact Hready1.
    - exact Haddr.
    - exact Hbytes.
    - exact Hwrites.
    exists q2. split; [exact Hr|]. split.
    { rewrite Nat.eqb_refl in Ho. exact Ho. }
    exact Hred. }
  (* the LF, after the loop *)
  destruct Hloop as [q2 [Hready2 [Ho Hredloop]]].
  destruct (Hwrites q2 Byte.x0a Hready2) as [q3 [Hready3 Hwrite]].
  assert (Hwrite' : write_event stdout q2 Byte.x0a q3) by exact Hwrite.
  unfold write_event in Hwrite'.
  destruct Hwrite' as [Hgood3 Hwcall].
  unfold write_call in Hwcall.
  destruct Hwcall as [Hwred Hwstdout].
  exists q3. split; [exact Hready3|]. split.
  { (* the count call leaves stdout alone *)
    assert (Hq1 : stdout (fst q1) = stdout (fst q)).
    { unfold count_call in Hccall. destruct Hccall as [_ Hq1]. exact Hq1. }
    rewrite <- Hq1.
    rewrite Hwstdout. rewrite Ho.
    rewrite List.app_assoc. reflexivity. }
  (* the reduction: the count, the local_set, the block, the loop, the LF *)
  (* the count call *)
  assert (Hredcount' : reduce_trans
            (at_code q (Build_frame [num I32.zero; num I32.zero] echo_inst)
                       (run_code [] (BI_call 0%N ::
                         (BI_local_set 0%N :: BI_block empty_block [echo_loop] ::
                          (literal 10) :: BI_call 2%N :: BI_drop :: nil))))
            (at_code q1 (Build_frame [num I32.zero; num I32.zero] echo_inst)
                       (run_code (num (I32.repr (arg_count_result operands)) :: nil)
                          (BI_local_set 0%N :: BI_block empty_block [echo_loop] ::
                           (literal 10) :: BI_call 2%N :: BI_drop :: nil)))).
  { change (reduce_trans
      (at_code q (Build_frame [num I32.zero; num I32.zero] echo_inst)
                 (run_code [] (BI_call 0%N :: (BI_local_set 0%N :: BI_block empty_block [echo_loop] :: (literal 10) :: BI_call 2%N :: BI_drop :: nil))))
      (at_code q1 (Build_frame [num I32.zero; num I32.zero] echo_inst)
                 (run_code (num (I32.repr (arg_count_result operands)) :: nil)
                    (BI_local_set 0%N :: BI_block empty_block [echo_loop] :: (literal 10) :: BI_call 2%N :: BI_drop :: nil)))) in Hredcount.
    exact Hredcount. }
  (* the local_set puts the count in local 0 *)
  eapply rt_trans with
    (y := at_code q1 (Build_frame [num (cnt (List.length operands)); num I32.zero] echo_inst)
                   (run_code [] (BI_block empty_block [echo_loop] ::
                                 (literal 10) :: BI_call 2%N :: BI_drop :: nil))).
  { eapply rt_trans with
      (y := at_code q1 (Build_frame [num I32.zero; num I32.zero] echo_inst)
                     (run_code (num (I32.repr (arg_count_result operands)) :: nil)
                        (BI_local_set 0%N :: BI_block empty_block [echo_loop] ::
                         (literal 10) :: BI_call 2%N :: BI_drop :: nil))).
    { exact Hredcount'. }
    { apply set_rule with (j := 0%N)
          (locs := [num (cnt (List.length operands)); num I32.zero]).
      - simpl. lia.
      - reflexivity. } }
  { (* into the block, then the loop, then the LF *)
    eapply rt_trans with
      (y := at_code q1 (Build_frame [num (cnt (List.length operands)); num I32.zero] echo_inst)
                     (in_echo (run_code [] echo_inner))).
    { apply echo_enter_block. }
    { eapply rt_trans with
        (y := at_code q2 (Build_frame [num (cnt (List.length operands));
                                       num (cnt (List.length operands))] echo_inst)
                       (to_e_list echo_tail)).
      { exact Hredloop. }
      { (* the LF write *)
        eapply rt_trans with
          (y := at_code q2 (Build_frame [num (cnt (List.length operands));
                                         num (cnt (List.length operands))] echo_inst)
                         (run_code (num (I32.repr 10) :: nil)
                            (BI_call 2%N :: BI_drop :: nil))).
        { apply (const_rule q2
                   (Build_frame [num (cnt (List.length operands));
                                 num (cnt (List.length operands))] echo_inst)
                   [] (VAL_int32 (I32.repr 10)) (BI_call 2%N :: BI_drop :: nil)). }
        { apply (write_lf_run stdout ready q2 q3
                   (Build_frame [num (cnt (List.length operands));
                                 num (cnt (List.length operands))] echo_inst)).
          - reflexivity.
          - exact Hwrite. } } } }
Qed.

End Execution.

(* --- the milestone's statement --- *)

(* The contract's statement, for the instances and the host it quantifies. The
   section's lemmas are generalised over exactly those, so the proof
   instantiates them with the contract's own. *)
Lemma echo_operands_proof
    {hh : host_function_class} {mm : BlockUpdateMemory}
    {rr : @host hh mm}
    (stdout : host_state -> list Byte.byte)
    (operands : list (list Byte.byte))
    (ready : machine -> Prop)
    (inst_root inst_echo : moduleinst)
    (ad_read ad_write ad_count ad_byte : funcaddr)
    (rc rb rw : funcaddr)
    (ent : funcaddr)
    (Hex_count : exported root_module inst_root "arg_count" rc)
    (Hex_byte : exported root_module inst_root "arg_byte" rb)
    (Hex_write : exported root_module inst_root "write_byte" rw)
    (Hex_echo : exported echo_module inst_echo "echo" ent)
    (Hlinked : forall q, ready q ->
       echo_linked root_module echo_module inst_root inst_echo
         ad_read ad_write ad_count ad_byte rc rb rw q)
    (Hmodel : host_model stdout operands ad_count ad_byte ad_write ready)
    (Haddr : addressable operands) :
  forall q f, ready q ->
  exists q',
    stdout (fst q') = stdout (fst q) ++ echo_output operands /\
    reduce_trans (fst q, snd q, f, invocation ent [])
                  (fst q', snd q', f, []).
Proof.
  intros q f Hready.
  (* the proof's models come from the contract's host model *)
  destruct (echo_models_of_contract (hfc := hh) (memory := mm) (runtime := rr)
              ad_read ad_write ad_count ad_byte rc rb rw inst_root inst_echo
              stdout operands ready Hlinked Hmodel) as [Hbytes Hwrites].
  (* the count, from root's arg_count *)
  destruct (echo_count_event_of_host_model (hfc := hh) (memory := mm) (runtime := rr)
              ad_read ad_write ad_count ad_byte rc rb rw inst_root inst_echo
              stdout operands ready
              (fun q0 Hq0 => Hlinked q0 Hq0) Hmodel q Hready)
    as [q1 [Hready1 Hcount]].
  (* the linking gives the store's own function for the echo export *)
  destruct (Hlinked q Hready) as [Hrootlink Hecholink].
  unfold echo_linked in Hecholink.
  destruct (echo_linked_shape (snd q) inst_echo rc rb rw Hecholink)
    as [own_operand [own_echo [own_start [Hfuncs [Hown_op [Hown_echo Hown_start]]]]]].
  (* the export at index 4 is the module's own echo function *)
  assert (Hentry : ent = own_echo).
  { pose proof (echo_export_echo inst_echo ent Hex_echo) as Hexp.
    rewrite Hfuncs in Hexp. cbn in Hexp. injection Hexp as <-. reflexivity. }
  (* echo runs: the body is echo_body, the locals are the count and the index *)
  destruct (echo_runs (hfc := hh) (memory := mm) (runtime := rr)
              ad_read ad_write ad_count ad_byte rc rb rw inst_root inst_echo
              Hex_count Hex_byte Hex_write
              stdout operands ready
              (fun q0 Hq0 => Hlinked q0 Hq0) q Hready Haddr Hbytes Hwrites
              (ex_intro _ q1 (conj Hready1 Hcount)))
    as [q2 [Hready2 [Hout2 Hrun2]]].
  (* the invocation itself *)
  assert (Hcall : reduce_trans
            (fst q, snd q, f, invocation ent [])
            (fst q2, snd q2, f, [])).
  { eapply rt_trans.
    { apply (invoke_native q q2 f ent inst_echo 4%N
               [T_num T_i32; T_num T_i32] echo_body
               [] []
               [] [num I32.zero; num I32.zero] []
               (Build_frame [num (cnt (List.length operands));
                             num (cnt (List.length operands))] inst_echo));
      try reflexivity.
      - rewrite Hentry. exact Hown_echo.
      - (* the body: echo's code runs from the count call to the LF *)
        exact Hrun2. }
    apply rt_refl. }
  exists q2. split.
  { (* the bytes echo writes *)
    unfold echo_output.
    rewrite Hout2.
    rewrite echo_bytes_join. reflexivity. }
  exact Hcall.
Qed.

Theorem join_accepted : EchoContract.join root_bytes echo_bytes.
Proof.
  exists root_module, echo_module.
  split; [exact root_decodes |]. split; [exact echo_decodes |].
  intros hh mm rr.
  split; [apply echo_is_linkable |].
  (* echo_operands quantifies the instances, the addresses, the exports, the
     linking and the host's model; supply the contract's own. *)
  intros stdout operands ready inst_root inst_echo
         ad_read ad_write ad_count ad_byte rc rb rw ent
         Hex_count Hex_byte Hex_write Hex_echo Hlinked Hmodel Haddr.
  apply (echo_operands_proof (hh := hh) (mm := mm) (rr := rr)
           stdout operands ready inst_root inst_echo
           ad_read ad_write ad_count ad_byte rc rb rw ent
           Hex_count Hex_byte Hex_write Hex_echo Hlinked Hmodel Haddr).
Qed.

Print Assumptions join_accepted.
