From Stdlib Require Import List NArith ZArith Lia Strings.Byte Strings.String
  Relations.Relation_Operators.
From mathcomp Require ssrbool ssrnat seq.
From Wasm Require Import datatypes operations binary_format_parser opsem.
From RootIO Require Import ArtifactBytes.
From RootIO Require Root Steps.
From Specs Require RootContract.
From Specs Require Import WcContract.

Import ListNotations.
Local Open Scope list_scope.

(* Proof of the wc milestone: WcContract.accepted artifact_bytes wc_bytes.

   The step lemmas below (lifting through labels and frames, local
   access, calls) follow targets/root/Root.v and targets/cat/Cat.v. They
   are copied here so this proof depends only on the wc contract; they can
   move to a shared targets/root/Steps.v later. *)

Module I32 := Wasm_int.Int32.

(** * The decoded artifacts *)

Definition i32_type := T_num T_i32.
Definition literal n := BI_const_num (VAL_int32 (I32.repr n)).
Definition empty_block := BT_valtype None.
Definition relop op := BI_relop T_i32 (Relop_i op).
Definition binop op := BI_binop T_i32 (Binop_i op).

(* targets/wc/wc.wat. Locals of count: 0 lines, 1 bytes, 2 last read. *)
Definition count_loop_body := [
  BI_call 0%N; BI_local_set 2%N;
  BI_local_get 2%N; literal (-1); relop ROI_eq; BI_br_if 2%N;
  BI_local_get 2%N; literal 255; relop (ROI_gt SX_U); BI_br_if 1%N;
  BI_local_get 0%N; BI_local_get 2%N; literal 10; relop ROI_eq; binop BOI_add;
  BI_local_set 0%N;
  BI_local_get 1%N; literal 1; binop BOI_add; BI_local_set 1%N;
  BI_br 0%N].
Definition count_loop := BI_loop empty_block count_loop_body.
Definition count_result := [BI_local_get 0%N; BI_local_get 1%N].
Definition count_type := Tf [] [i32_type; i32_type].
Definition count_code :=
  Build_module_func 3%N [i32_type; i32_type; i32_type]
    (BI_block empty_block [BI_block empty_block [count_loop]; BI_unreachable]
     :: count_result).

Definition emit_code :=
  Build_module_func 4%N []
    [BI_local_get 0%N; BI_call 1%N;
     BI_if empty_block [BI_call 2%N; BI_unreachable] []].
Definition pad_body :=
  [literal 32; BI_call 4%N; BI_local_get 0%N; literal 1;
   binop BOI_sub; BI_call 5%N].
Definition pad_code :=
  Build_module_func 4%N []
    [BI_local_get 0%N; literal 0; relop (ROI_gt SX_S);
     BI_if empty_block pad_body []].
Definition field_code :=
  Build_module_func 5%N []
    [BI_local_get 0%N; literal 10; relop (ROI_ge SX_U);
     BI_if empty_block
       [BI_local_get 0%N; literal 10; binop (BOI_div SX_U);
        BI_local_get 1%N; literal 1; binop BOI_sub; BI_call 6%N]
       [BI_local_get 1%N; literal 1; binop BOI_sub; BI_call 5%N];
     BI_local_get 0%N; literal 10; binop (BOI_rem SX_U); literal 48; binop BOI_add;
     BI_call 4%N].
Definition start_code :=
  Build_module_func 2%N [i32_type]
    [BI_call 3%N; BI_local_set 0%N; literal 7; BI_call 6%N;
     literal 32; BI_call 4%N;
     BI_local_get 0%N; literal 7; BI_call 6%N;
     literal 10; BI_call 4%N].

Definition wc_module :=
  Build_module
    [Root.read_type; Root.write_type; Tf [] []; count_type; Tf [i32_type] [];
     Tf [i32_type; i32_type] []]
    [count_code; emit_code; pad_code; field_code; start_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root") (byte_name "read_byte") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "write_byte") (MID_func 1%N);
     Build_module_import (byte_name "root_host") (byte_name "fail") (MID_func 2%N)]
    [Build_module_export (byte_name "count") (MED_func 3%N);
     Build_module_export (byte_name "_start") (MED_func 7%N)].

Lemma wc_decodes : run_parse_module wc_bytes = Some wc_module.
Proof. vm_compute. reflexivity. Qed.

(** * Arithmetic facts *)

Definition num (v : I32.int) := VAL_num (VAL_int32 v).
Definition cnt (n : nat) := I32.repr (Z.of_nat n).
Definition byte_word (b : Byte.byte) := I32.repr (Z.of_N (Byte.to_N b)).
Definition newline (b : Byte.byte) : nat := if Byte.eqb Byte.x0a b then 1 else 0.

Lemma word_cnt n : word n = num (cnt n).
Proof. reflexivity. Qed.

Lemma cnt_succ n : I32.add (cnt n) I32.one = cnt (S n).
Proof.
  unfold cnt. rewrite I32.add_unsigned. apply I32.eqm_samerepr.
  rewrite Nat2Z.inj_succ, <- Z.add_1_r.
  apply I32.eqm_add; [apply I32.eqm_unsigned_repr_l, I32.eqm_refl | apply I32.eqm_refl].
Qed.

Lemma cnt_newline n b :
  I32.add (cnt n) (wasm_bool (Byte.eqb Byte.x0a b)) = cnt (n + newline b).
Proof.
  unfold newline. destruct (Byte.eqb Byte.x0a b); simpl wasm_bool.
  - rewrite cnt_succ. f_equal. lia.
  - rewrite I32.add_zero. f_equal. lia.
Qed.

Lemma byte_not_eof b :
  wasm_bool (app_relop (Relop_i ROI_eq) (VAL_int32 (byte_word b)) (VAL_int32 (I32.repr (-1))))
  = I32.zero.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma byte_in_range b :
  wasm_bool (app_relop (Relop_i (ROI_gt SX_U)) (VAL_int32 (byte_word b)) (VAL_int32 (I32.repr 255)))
  = I32.zero.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma byte_is_newline b :
  app_relop (Relop_i ROI_eq) (VAL_int32 (byte_word b)) (VAL_int32 (I32.repr 10))
  = Byte.eqb Byte.x0a b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma counts_cons b rest :
  counts (b :: rest) = (newline b + fst (counts rest), S (snd (counts rest))).
Proof. unfold counts, newline. simpl. destruct (Byte.eqb Byte.x0a b); reflexivity. Qed.

(** * List facts for the linking hypotheses *)

Lemma forall2_right {A B} (P : A -> B -> Prop) xs ys i y :
  Forall2 P xs ys -> nth_error ys i = Some y ->
  exists x, nth_error xs i = Some x /\ P x y.
Proof.
  intro H; revert i; induction H as [| x y' xs ys Hxy H IH]; intros [| i] Hy;
    simpl in *; try discriminate.
  - injection Hy as <-. now exists x.
  - now apply IH.
Qed.

Lemma forall2_left {A B} (P : A -> B -> Prop) xs ys i x :
  Forall2 P xs ys -> nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ P x y.
Proof.
  intro H; revert i; induction H as [| x' y xs ys Hxy H IH]; intros [| i] Hx;
    simpl in *; try discriminate.
  - injection Hx as <-. now exists y.
  - now apply IH.
Qed.

Lemma lookup_own {T} (imports own : list T) n i a :
  List.length imports = n ->
  lookup_N (imports ++ own) (N.of_nat (n + i)) = Some a ->
  nth_error own i = Some a.
Proof.
  intros <- H. unfold lookup_N in H. rewrite Nat2N.id, nth_error_app2 in H by lia.
  now replace (List.length imports + i - List.length imports) with i in H by lia.
Qed.

Lemma lookup_import {T} (imports own : list T) i a :
  nth_error imports i = Some a ->
  lookup_N (imports ++ own) (N.of_nat i) = Some a.
Proof.
  intro H. unfold lookup_N. rewrite Nat2N.id, nth_error_app1; [exact H |].
  apply nth_error_Some. congruence.
Qed.

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(** * Linking facts *)

(* Forget only the stored function typing, preserving the same resolver. *)
Lemma root_read_linked s inst adapter_read :
  linked s Root.root_module inst (root_imports adapter_read) ->
  RootContract.linked s Root.root_module inst (root_imports adapter_read).
Proof.
  intros [Htypes [imports [own [Hfuncs [Himports Hown]]]]].
  split; [exact Htypes |].
  exists imports, own. split; [exact Hfuncs | split; [| exact Hown]].
  clear Hfuncs.
  induction Himports as [| imp addr imps addrs [[index [ty [fn [Hdesc _]]]] Hresolve] _ IH].
  - constructor.
  - constructor; [| exact IH]. split; [now exists index | exact Hresolve].
Qed.

(* What `linked` and `exported` pin down for wc. *)
Lemma wc_facts s inst root_read entry :
  linked s wc_module inst (wc_imports root_read) ->
  exported wc_module inst "count" entry ->
  lookup_N (inst_funcs inst) 0%N = Some root_read /\
  lookup_N (s_funcs s) entry = Some (FC_func_native count_type inst count_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]] [index [Hin Hlookup]].
  simpl in Hin.
  destruct Hin as [Hin | [Hin | []]]; injection Hin; intros; subst index;
    [| discriminate].
  pose proof (Forall2_length Himports) as Hlen; simpl in Hlen.
  rewrite Hfuncs in Hlookup |- *.
  split.
  - destruct (forall2_left _ _ _ 0 _ Himports eq_refl) as [a [Ha [_ Hresolve]]].
    rewrite (Hresolve eq_refl eq_refl) in Ha.
    apply (lookup_import _ _ 0); exact Ha.
  - apply (lookup_own _ _ 3 0) in Hlookup; [| exact (eq_sym Hlen)].
    destruct (forall2_right _ _ _ 0 _ Hown Hlookup) as [func [Hfunc [type [Htype Hstore]]]].
    injection Hfunc as <-. injection Htype as <-. exact Hstore.
Qed.

(** * Generic step lemmas *)

Definition config := (host_state * store_record * frame * list administrative_instruction)%type.
Definition at_code (q : machine) f es : config := (fst q, snd q, f, es).

Lemma step_then q f es q' f' es' finish :
  reduce (fst q) (snd q) f es (fst q') (snd q') f' es' ->
  reduce_trans (at_code q' f' es') finish ->
  reduce_trans (at_code q f es) finish.
Proof.
  intros Hstep Hrun. eapply rt_trans with (y := at_code q' f' es'); [apply rt_step; exact Hstep | exact Hrun].
Qed.

Lemma lift_hole {k} (hole : lholed k) q f es q' f' es' :
  reduce_trans (at_code q f es) (at_code q' f' es') ->
  reduce_trans (at_code q f (lfill hole es)) (at_code q' f' (lfill hole es')).
Proof.
  intro Hrun.
  set (lift := fun (c : config) =>
    let '(hs, s, fr, code) := c in (hs, s, fr, lfill hole code)).
  change (reduce_trans (lift (at_code q f es)) (lift (at_code q' f' es'))).
  induction Hrun.
  - apply rt_step.
    destruct x as [[[hs s] f0] body], y as [[[hs' s'] f1] body']; simpl in *.
    eapply r_label; [exact H | reflexivity | reflexivity].
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

(* Code inside a function body: a value stack (top first) and the
   remaining basic instructions. *)
Definition run_code (stack : list value) (rest : list basic_instruction) :=
  v_to_e_list (rev stack) ++ to_e_list rest.

Lemma v_to_e_list_snoc stack v :
  v_to_e_list (rev (v :: stack)) = v_to_e_list (rev stack) ++ [v_to_e v].
Proof. unfold v_to_e_list. simpl. now rewrite List.map_app. Qed.

Lemma run_code_push stack v rest :
  run_code (v :: stack) rest = v_to_e_list (rev stack) ++ [v_to_e v] ++ to_e_list rest.
Proof. unfold run_code. rewrite v_to_e_list_snoc. now rewrite <- List.app_assoc. Qed.

Lemma get_rule q f stack j v rest :
  lookup_N (f_locs f) j = Some v ->
  reduce_trans (at_code q f (run_code stack (BI_local_get j :: rest)))
               (at_code q f (run_code (v :: stack) rest)).
Proof.
  intro Hj. rewrite run_code_push. unfold run_code. simpl to_e_list.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
  - apply r_local_get; exact Hj.
  - reflexivity.
  - reflexivity.
Qed.

Lemma const_rule q f stack c rest :
  reduce_trans (at_code q f (run_code stack (BI_const_num c :: rest)))
               (at_code q f (run_code (VAL_num c :: stack) rest)).
Proof. rewrite run_code_push. apply rt_refl. Qed.

Lemma set_rule q f stack j v rest locs :
  N.to_nat j < List.length (f_locs f) ->
  locs = seq.set_nth (VAL_num (VAL_int32 I32.zero)) (f_locs f) (N.to_nat j) v ->
  reduce_trans (at_code q f (run_code (v :: stack) (BI_local_set j :: rest)))
               (at_code q (Build_frame locs (f_inst f)) (run_code stack rest)).
Proof.
  intros Hj Hlocs. unfold run_code at 1. rewrite v_to_e_list_snoc, <- List.app_assoc.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e v; AI_basic (BI_local_set j)]) (es' := []).
  - eapply r_local_set with (vd := VAL_num (VAL_int32 I32.zero)); [reflexivity | exact (ssrbool.introT ssrnat.ltP Hj) | exact Hlocs].
  - reflexivity.
  - reflexivity.
Qed.

Lemma relop_rule q f stack a b op rest :
  reduce_trans (at_code q f (run_code (num b :: num a :: stack) (relop op :: rest)))
    (at_code q f (run_code (num (wasm_bool (app_relop (Relop_i op) (VAL_int32 a) (VAL_int32 b)))
                            :: stack) rest)).
Proof.
  rewrite run_code_push. unfold run_code.
  rewrite !v_to_e_list_snoc, <- !List.app_assoc.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num a); v_to_e (num b); AI_basic (relop op)]).
  - apply r_simple, rs_relop. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma add_rule q f stack a b rest :
  reduce_trans (at_code q f (run_code (num b :: num a :: stack) (binop BOI_add :: rest)))
    (at_code q f (run_code (num (I32.add a b) :: stack) rest)).
Proof.
  rewrite run_code_push. unfold run_code.
  rewrite !v_to_e_list_snoc, <- !List.app_assoc.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num a); v_to_e (num b); AI_basic (binop BOI_add)]).
  - apply r_simple. eapply rs_binop_success; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma bin_rule q f stack a b c op rest :
  app_binop (Binop_i op) (VAL_int32 a) (VAL_int32 b) = Some (VAL_int32 c) ->
  reduce_trans (at_code q f (run_code (num b :: num a :: stack) (binop op :: rest)))
               (at_code q f (run_code (num c :: stack) rest)).
Proof.
  intro Hbin. rewrite run_code_push. unfold run_code.
  rewrite !v_to_e_list_snoc, <- !List.app_assoc.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num a); v_to_e (num b); AI_basic (binop op)]).
  - apply r_simple. eapply rs_binop_success; [reflexivity | exact Hbin].
  - reflexivity.
  - reflexivity.
Qed.

Lemma select_branch q q' f yes no rest (take_yes : bool) :
  reduce_trans (at_code q f (to_e_list (if take_yes then yes else no)))
               (at_code q' f []) ->
  reduce_trans
    (at_code q f (run_code [num (wasm_bool take_yes)]
      (BI_if empty_block yes no :: rest)))
    (at_code q' f (to_e_list rest)).
Proof.
  intro Hbody.
  set (picked := if take_yes then yes else no) in *.
  eapply step_then with (q' := q) (f' := f)
      (es' := to_e_list (BI_block empty_block picked :: rest)).
  - eapply r_label with (lh := LH_base [] (to_e_list rest))
      (es := [v_to_e (num (wasm_bool take_yes)); AI_basic (BI_if empty_block yes no)])
      (es' := [AI_basic (BI_block empty_block picked)]).
    + subst picked. destruct take_yes.
      * apply r_simple, rs_if_true. change (I32.one <> I32.zero). discriminate.
      * apply r_simple, rs_if_false. reflexivity.
    + reflexivity.
    + reflexivity.
  - eapply step_then with (q' := q) (f' := f)
      (es' := [AI_label 0 [] (to_e_list picked)] ++ to_e_list rest).
    + eapply r_label with (lh := LH_base [] (to_e_list rest))
        (es := [AI_basic (BI_block empty_block picked)]).
      * eapply r_block with (vs := []) (t1s := []) (t2s := []); reflexivity.
      * reflexivity.
      * reflexivity.
    + eapply rt_trans.
      * refine (Steps.lift_run (LH_rec [] 0 [] (LH_base [] []) (to_e_list rest))
          (fun body => [AI_label 0 [] body] ++ to_e_list rest)
          q f _ q' f [] _ Hbody).
        intro code. simpl. now rewrite List.app_nil_r.
      * apply rt_step. eapply r_label with (lh := LH_base [] (to_e_list rest))
          (es := [AI_label 0 [] []]) (es' := []).
        -- apply r_simple, rs_label_const. reflexivity.
        -- reflexivity.
        -- reflexivity.
Qed.

Lemma br_if_false_rule q f stack i rest :
  reduce_trans (at_code q f (run_code (num I32.zero :: stack) (BI_br_if i :: rest)))
               (at_code q f (run_code stack rest)).
Proof.
  unfold run_code at 1. rewrite v_to_e_list_snoc, <- List.app_assoc.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num I32.zero); AI_basic (BI_br_if i)]) (es' := []).
  - apply r_simple, rs_br_if_false. reflexivity.
  - reflexivity.
  - unfold run_code. reflexivity.
Qed.

Lemma br_if_true_rule q f stack i rest :
  reduce_trans (at_code q f (run_code (num I32.one :: stack) (BI_br_if i :: rest)))
               (at_code q f (run_code stack (BI_br i :: rest))).
Proof.
  unfold run_code at 1. rewrite v_to_e_list_snoc, <- List.app_assoc.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num I32.one); AI_basic (BI_br_if i)]) (es' := [AI_basic (BI_br i)]).
  - apply r_simple, rs_br_if_true. discriminate.
  - reflexivity.
  - reflexivity.
Qed.

Lemma call_rule q q' f stack i a r rest :
  lookup_N (inst_funcs (f_inst f)) i = Some a ->
  reduce_trans (at_code q f (invocation a [])) (at_code q' f [v_to_e r]) ->
  reduce_trans (at_code q f (run_code stack (BI_call i :: rest)))
               (at_code q' f (run_code (r :: stack) rest)).
Proof.
  intros Ha Hcall. rewrite run_code_push. unfold run_code. simpl to_e_list.
  eapply step_then.
  - eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
    + apply r_call; exact Ha.
    + reflexivity.
    + reflexivity.
  - exact (lift_hole (LH_base (rev stack) (to_e_list rest)) _ _ _ _ _ _ Hcall).
Qed.

Definition within_wrapper (caller : frame) (arity : nat) (c : config) : config :=
  let '(hs, s, f, code) := c in
  (hs, s, caller, [AI_frame arity f [AI_label arity [] code]]).

Lemma lift_into_wrapper caller arity start finish :
  reduce_trans start finish ->
  reduce_trans (within_wrapper caller arity start) (within_wrapper caller arity finish).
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
Lemma invoke_native q q' caller entry inst type_index locals code ts1 ts2 defaults results final :
  lookup_N (s_funcs (snd q)) entry =
    Some (FC_func_native (Tf ts1 ts2) inst (Build_module_func type_index locals code)) ->
  ts1 = [] ->
  default_vals locals = Some defaults ->
  List.length results = List.length ts2 ->
  const_list (v_to_e_list results) = true ->
  reduce_trans (at_code q (Build_frame defaults inst) (to_e_list code))
               (at_code q' final (v_to_e_list results)) ->
  reduce_trans (at_code q caller (invocation entry []))
               (at_code q' caller (v_to_e_list results)).
Proof.
  intros Hentry -> Hdefaults Hlength Hconst Hbody.
  eapply step_then.
  - eapply r_invoke_native with (vs := []) (ts1 := []) (ts2 := ts2) (ts := locals)
      (defaults := defaults); try reflexivity; eassumption.
  - eapply rt_trans with (y := within_wrapper caller (List.length ts2)
        (at_code q' final (v_to_e_list results))).
    + exact (lift_into_wrapper caller (List.length ts2) _ _ Hbody).
    + cbn [within_wrapper at_code fst snd]. eapply step_then.
      * apply r_frame, r_simple, rs_label_const. exact Hconst.
      * apply rt_step, r_simple, rs_local_const.
        -- exact Hconst.
        -- unfold v_to_e_list. now rewrite List.length_map.
Qed.

(** * The count loop *)

Definition frame3 inst lines bytes last :=
  Build_frame [num lines; num bytes; num last] inst.

Definition tail_code := to_e_list count_result.
Definition eof_hole : lholed 1 :=
  LH_rec [] 0 [] (LH_base [] [AI_basic BI_unreachable]) tail_code.
Definition error_hole : lholed 2 :=
  LH_rec [] 0 [] (LH_rec [] 0 [] (LH_base [] []) [AI_basic BI_unreachable]) tail_code.
Definition loop_hole : lholed 3 :=
  LH_rec [] 0 []
    (LH_rec [] 0 [] (LH_rec [] 0 [AI_basic count_loop] (LH_base [] []) [])
       [AI_basic BI_unreachable])
    tail_code.
Definition enter_loop := lfill error_hole [AI_basic count_loop].
Definition in_loop es := lfill loop_hole es.

Lemma unroll q f :
  reduce_trans (at_code q f enter_loop)
               (at_code q f (in_loop (run_code [] count_loop_body))).
Proof.
  apply rt_step.
  eapply r_label with (lh := error_hole) (es := [AI_basic count_loop]).
  - eapply r_loop with (vs := []) (t1s := []) (t2s := []); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma repeat_loop q f :
  reduce_trans (at_code q f (in_loop (run_code [] [BI_br 0%N])))
               (at_code q f enter_loop).
Proof.
  apply rt_step.
  eapply r_label with (lh := error_hole).
  - apply r_simple.
    eapply rs_br with (vs := []) (lh := LH_base [] []) (i := 0); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma exit_loop q f rest :
  reduce_trans (at_code q f (in_loop (run_code [] (BI_br 2%N :: rest))))
               (at_code q f tail_code).
Proof.
  apply rt_step.
  eapply r_label with (lh := LH_base [] tail_code).
  - apply r_simple.
    eapply rs_br with (vs := []) (i := 2)
      (lh := LH_rec [] 0 [] (LH_rec [] 0 [AI_basic count_loop] (LH_base [] (to_e_list rest ++ [])) [])
               [AI_basic BI_unreachable]); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Context (stdin : host_state -> list Byte.byte) (ready : machine -> Prop).
Context (root_inst wc_inst : moduleinst) (adapter_read root_read entry : funcaddr).
Hypothesis host_reads : stdin_host stdin ready adapter_read.
Hypothesis ready_linked : forall q, ready q ->
  linked (snd q) Root.root_module root_inst (root_imports adapter_read) /\
  linked (snd q) wc_module wc_inst (wc_imports root_read).
Hypothesis root_export : exported Root.root_module root_inst "read_byte" root_read.
Hypothesis wc_export : exported wc_module wc_inst "count" entry.

(* One call of root's read_byte returns the next stdin byte and consumes it. *)
Lemma read_through_root q caller :
  ready q ->
  exists q', ready q' /\ stdin (fst q') = tl (stdin (fst q)) /\
    reduce_trans (at_code q caller (invocation root_read []))
      (at_code q' caller [v_to_e (num (I32.repr (next_read (stdin (fst q)))))]).
Proof.
  intro Hready.
  pose proof (root_read_linked _ _ _ (proj1 (ready_linked q Hready))) as Hlinked.
  destruct (host_reads q Hready) as [q' [Hready' [Hstdin Hrun]]].
  exists q'. split; [exact Hready' | split; [exact Hstdin |]].
  exact (Root.root_read_forwards_at (snd q) root_inst (root_imports adapter_read) adapter_read root_read
    Hlinked (fun _ H => H eq_refl eq_refl) root_export
    (fst q) (fst q') (snd q') (I32.repr (next_read (stdin (fst q)))) Hrun caller).
Qed.

Lemma count_call q f stack rest :
  ready q -> f_inst f = wc_inst ->
  exists q', ready q' /\ stdin (fst q') = tl (stdin (fst q)) /\
    reduce_trans (at_code q f (run_code stack (BI_call 0%N :: rest)))
      (at_code q' f (run_code (num (I32.repr (next_read (stdin (fst q)))) :: stack) rest)).
Proof.
  intros Hready Hinst.
  destruct (wc_facts _ _ _ _ (proj2 (ready_linked q Hready)) wc_export) as [Himport _].
  destruct (read_through_root q f Hready) as [q' [Hready' [Hstdin Hrun]]].
  exists q'. split; [exact Hready' | split; [exact Hstdin |]].
  eapply call_rule; [rewrite Hinst; exact Himport | exact Hrun].
Qed.

Lemma byte_iteration q b rest lines bytes last :
  ready q -> stdin (fst q) = b :: rest ->
  exists q', ready q' /\ stdin (fst q') = rest /\
    reduce_trans (at_code q (frame3 wc_inst (cnt lines) (cnt bytes) last) enter_loop)
      (at_code q' (frame3 wc_inst (cnt (lines + newline b)) (cnt (S bytes)) (byte_word b))
         enter_loop).
Proof.
  intros Hready Hstdin.
  destruct (count_call q (frame3 wc_inst (cnt lines) (cnt bytes) last) [] (List.tl count_loop_body)
              Hready eq_refl) as [q' [Hready' [Hstdin' Hcall]]].
  rewrite Hstdin in Hstdin', Hcall. simpl in Hstdin'.
  exists q'. split; [exact Hready' | split; [exact Hstdin' |]].
  eapply rt_trans; [apply unroll |].
  eapply rt_trans; [| apply repeat_loop].
  apply lift_hole.
  change (count_loop_body) with (BI_call 0%N :: List.tl count_loop_body).
  eapply rt_trans; [exact Hcall |].
  change (next_read (b :: rest)) with (Z.of_N (Byte.to_N b)).
  fold (byte_word b).
  cbn [List.tl count_loop_body].
  unfold literal, relop, binop.
  eapply rt_trans; [apply set_rule with (j := 2%N); [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |]; simpl f_locs.
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |]. rewrite byte_not_eof.
  eapply rt_trans; [apply br_if_false_rule |].
  eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |]. rewrite byte_in_range.
  eapply rt_trans; [apply br_if_false_rule |].
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |]. rewrite byte_is_newline.
  eapply rt_trans; [apply add_rule |]. rewrite cnt_newline.
  eapply rt_trans; [apply set_rule with (j := 0%N); [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply add_rule |]. change (I32.repr 1) with I32.one. rewrite cnt_succ.
  apply set_rule with (j := 1%N); [simpl; lia | reflexivity].
Qed.

Lemma eof_iteration q lines bytes last :
  ready q -> stdin (fst q) = [] ->
  exists q', ready q' /\
    reduce_trans (at_code q (frame3 wc_inst (cnt lines) (cnt bytes) last) enter_loop)
      (at_code q' (frame3 wc_inst (cnt lines) (cnt bytes) (I32.repr (-1))) tail_code).
Proof.
  intros Hready Hstdin.
  destruct (count_call q (frame3 wc_inst (cnt lines) (cnt bytes) last) [] (List.tl count_loop_body)
              Hready eq_refl) as [q' [Hready' [_ Hcall]]].
  rewrite Hstdin in Hcall.
  exists q'. split; [exact Hready' |].
  eapply rt_trans; [apply unroll |].
  eapply rt_trans; [| apply exit_loop].
  apply lift_hole.
  change (count_loop_body) with (BI_call 0%N :: List.tl count_loop_body).
  eapply rt_trans; [exact Hcall |].
  cbn [List.tl count_loop_body next_read].
  unfold literal, relop.
  eapply rt_trans; [apply set_rule with (j := 2%N); [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |]; simpl f_locs.
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |].
  apply br_if_true_rule.
Qed.

Lemma count_loop_runs input : forall q lines bytes last,
  ready q -> stdin (fst q) = input ->
  exists q' last', ready q' /\
    reduce_trans (at_code q (frame3 wc_inst (cnt lines) (cnt bytes) last) enter_loop)
      (at_code q' (frame3 wc_inst (cnt (lines + fst (counts input)))
                                  (cnt (bytes + snd (counts input))) last') tail_code).
Proof.
  induction input as [| b rest IH]; intros q lines bytes last Hready Hstdin.
  - destruct (eof_iteration q lines bytes last Hready Hstdin) as [q' [Hready' Hrun]].
    exists q', (I32.repr (-1)). split; [exact Hready' |]. simpl. now rewrite !Nat.add_0_r.
  - destruct (byte_iteration q b rest lines bytes last Hready Hstdin)
      as [mid [Hmid [Hrest Hstep]]].
    destruct (IH mid (lines + newline b) (S bytes) (byte_word b) Hmid Hrest)
      as [q' [last' [Hready' Hrun]]].
    exists q', last'. split; [exact Hready' |].
    replace (lines + fst (counts (b :: rest)))
      with (lines + newline b + fst (counts rest)) by (rewrite counts_cons; simpl; lia).
    replace (bytes + snd (counts (b :: rest)))
      with (S bytes + snd (counts rest)) by (rewrite counts_cons; simpl; lia).
    eapply rt_trans; [exact Hstep | exact Hrun].
Qed.

Theorem count_returns_counts q f :
  ready q ->
  exists q', ready q' /\
    reduce_trans (fst q, snd q, f, invocation entry [])
                 (fst q', snd q', f,
                  v_to_e_list [word (fst (counts (stdin (fst q))));
                               word (snd (counts (stdin (fst q))))]).
Proof.
  intro Hready.
  destruct (wc_facts _ _ _ _ (proj2 (ready_linked q Hready)) wc_export) as [_ Hentry].
  destruct (count_loop_runs (stdin (fst q)) q 0 0 I32.zero Hready eq_refl)
    as [q' [last [Hready' Hloop]]].
  exists q'. split; [exact Hready' |]. rewrite !word_cnt.
  apply (invoke_native q q' f entry wc_inst 3%N [i32_type; i32_type; i32_type]
           (BI_block empty_block [BI_block empty_block [count_loop]; BI_unreachable]
            :: count_result) [] [i32_type; i32_type]
           [num I32.zero; num I32.zero; num I32.zero]
           [num (cnt (fst (counts (stdin (fst q)))));
            num (cnt (snd (counts (stdin (fst q)))))]
           (frame3 wc_inst (cnt (fst (counts (stdin (fst q)))))
                           (cnt (snd (counts (stdin (fst q))))) last));
    try reflexivity; try exact Hentry.
  (* Enter both blocks. *)
  eapply step_then.
  { eapply r_label with (lh := LH_base [] tail_code).
    - eapply r_block with (tb := empty_block) (vs := []) (t1s := []) (t2s := []); reflexivity.
    - reflexivity.
    - reflexivity. }
  eapply step_then.
  { eapply r_label with (lh := eof_hole).
    - eapply r_block with (tb := empty_block) (vs := []) (t1s := []) (t2s := []); reflexivity.
    - reflexivity.
    - reflexivity. }
  eapply rt_trans; [exact Hloop |].
  (* Push the two counters. *)
  change tail_code with (run_code [] count_result).
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  apply rt_refl.
Qed.

End Execution.

Section Printing.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.
Local Open Scope Z_scope.

Definition zword z := num (I32.repr z).

Lemma unsigned32 z : 0 <= z < 4294967296 -> I32.unsigned (I32.repr z) = z.
Proof. intro H. apply I32.unsigned_repr. change (0 <= z <= 4294967295). lia. Qed.

Lemma signed32 z : -20 <= z <= 7 -> I32.signed (I32.repr z) = z.
Proof. intro H. apply I32.signed_repr. change (-2147483648 <= z <= 2147483647). lia. Qed.

Lemma dec_width w : -20 <= w <= 7 -> I32.sub (I32.repr w) I32.one = I32.repr (w - 1).
Proof. intro H. rewrite I32.sub_signed, signed32 by exact H. reflexivity. Qed.

Lemma positive_width w : -20 <= w <= 7 ->
  app_relop (Relop_i (ROI_gt SX_S)) (VAL_int32 (I32.repr w)) (VAL_int32 I32.zero)
    = (0 <? w).
Proof.
  intro H. change (I32.lt I32.zero (I32.repr w) = (0 <? w)).
  unfold I32.lt. rewrite signed32 by exact H.
  change ((if Coqlib.zlt 0 w then true else false) = (0 <? w)).
  destruct (Coqlib.zlt 0 w); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma large_digit n : 0 <= n < 4294967296 ->
  app_relop (Relop_i (ROI_ge SX_U)) (VAL_int32 (I32.repr n)) (VAL_int32 (I32.repr 10))
    = negb (n <? 10).
Proof.
  intro H. change (negb (I32.ltu (I32.repr n) (I32.repr 10)) = negb (n <? 10)).
  f_equal. unfold I32.ltu. rewrite unsigned32 by exact H.
  change ((if Coqlib.zlt n 10 then true else false) = (n <? 10)).
  destruct (Coqlib.zlt n 10); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma digit_word n :
  zword (48 + n mod 10) = word (N.to_nat (Byte.to_N (decimal_byte n))).
Proof.
  unfold decimal_byte. pose proof (Z.mod_pos_bound n 10 ltac:(lia)) as H.
  set (r := n mod 10) in *.
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/
          r = 6 \/ r = 7 \/ r = 8 \/ r = 9) as Hr by lia.
  repeat (destruct Hr as [-> | Hr]; [reflexivity |]); now rewrite Hr.
Qed.

Lemma div10 n : 0 <= n < 4294967296 ->
  app_binop (Binop_i (BOI_div SX_U)) (VAL_int32 (I32.repr n)) (VAL_int32 (I32.repr 10)) =
  Some (VAL_int32 (I32.repr (n / 10))).
Proof.
  intro H. change (Some (VAL_int32 (I32.divu (I32.repr n) (I32.repr 10))) = Some (VAL_int32 (I32.repr (n / 10)))).
  unfold I32.divu. rewrite unsigned32 by exact H. reflexivity.
Qed.

Lemma rem10 n : 0 <= n < 4294967296 ->
  app_binop (Binop_i (BOI_rem SX_U)) (VAL_int32 (I32.repr n)) (VAL_int32 (I32.repr 10)) =
  Some (VAL_int32 (I32.repr (n mod 10))).
Proof.
  intro H. change (Some (VAL_int32 (I32.modu (I32.repr n) (I32.repr 10))) = Some (VAL_int32 (I32.repr (n mod 10)))).
  unfold I32.modu. rewrite unsigned32 by exact H. reflexivity.
Qed.

Lemma add_ascii n :
  I32.add (I32.repr (n mod 10)) (I32.repr 48) = I32.repr (48 + n mod 10).
Proof.
  rewrite I32.add_unsigned, (unsigned32 (n mod 10)) by (pose proof (Z.mod_pos_bound n 10); lia).
  change (I32.repr (n mod 10 + 48) = I32.repr (48 + n mod 10)). now rewrite Z.add_comm.
Qed.

Context (stdout : host_state -> list Byte.byte) (ready : machine -> Prop)
        (inst : moduleinst) (write emit pad field : funcaddr).

Hypothesis Hstore :
  forall q, ready q ->
    lookup_N (s_funcs (snd q)) emit = Some (FC_func_native (Tf [i32_type] []) inst emit_code) /\
    lookup_N (s_funcs (snd q)) pad = Some (FC_func_native (Tf [i32_type] []) inst pad_code) /\
    lookup_N (s_funcs (snd q)) field = Some (FC_func_native (Tf [i32_type; i32_type] []) inst field_code).
Hypothesis Hwrite : lookup_N (inst_funcs inst) 1%N = Some write.
Hypothesis Hemit : lookup_N (inst_funcs inst) 4%N = Some emit.
Hypothesis Hpad : lookup_N (inst_funcs inst) 5%N = Some pad.
Hypothesis Hfield : lookup_N (inst_funcs inst) 6%N = Some field.
Hypothesis writable :
  stdout_host stdout ready write.

Definition emitted (q q' : machine) bytes := ready q' /\ stdout (fst q') = stdout (fst q) ++ bytes.

Lemma emitted_then q mid q' first second :
  emitted q mid first -> emitted mid q' second -> emitted q q' (first ++ second).
Proof.
  intros [_ H1] [Hr H2]. split; [exact Hr |].
  now rewrite H2, H1, List.app_assoc.
Qed.

Lemma emit_byte q caller b : ready q ->
  exists q', emitted q q' [b] /\
    reduce_trans (at_code q caller (invocation emit [word (N.to_nat (Byte.to_N b))]))
                 (at_code q' caller []).
Proof.
  intro Hr.
  destruct (writable q b Hr) as [q' [Hr' [Hout Hrun]]].
  exists q'. split; [now split |].
  set (v := word (N.to_nat (Byte.to_N b))).
  set (f := Build_frame [v] inst).
  eapply (Steps.invoke_native (fst q) (snd q) (fst q') (snd q') caller inst emit 4%N
    [i32_type] [] [] [] (modfunc_body emit_code) [v] [] f); try reflexivity.
  - exact (proj1 (Hstore q Hr)).
  - change (reduce_trans (at_code q f (run_code [] (modfunc_body emit_code))) (at_code q' f [])).
    cbn [emit_code modfunc_body].
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans.
    + exact (Steps.prefix_call q q' f 1%N write [] [v] [word 0]
        [AI_basic (BI_if empty_block [BI_call 2%N; BI_unreachable] [])] Hwrite (Hrun f)).
    + exact (select_branch q' q' f [BI_call 2%N; BI_unreachable] [] [] false (rt_refl _ _ _)).
Qed.

Lemma pad_bytes fuel : forall q caller w,
  ready q -> -20 <= w <= 7 -> Z.to_nat w = fuel ->
  exists q', emitted q q' (List.repeat Byte.x20 fuel) /\
    reduce_trans (at_code q caller (invocation pad [zword w])) (at_code q' caller []).
Proof.
  induction fuel as [| n IH]; intros q caller w Hr Hwidth Hn.
  - assert ((0 <? w) = false) as Hpositive by (apply Z.ltb_ge; lia).
    exists q. split; [split; [exact Hr | now rewrite List.app_nil_r] |].
    set (f := Build_frame [zword w] inst).
    eapply (Steps.invoke_native (fst q) (snd q) (fst q) (snd q) caller inst pad 4%N
      [i32_type] [] [] [] (modfunc_body pad_code) [zword w] [] f); try reflexivity.
    + exact (proj1 (proj2 (Hstore q Hr))).
    + change (reduce_trans (at_code q f (run_code [] (modfunc_body pad_code))) (at_code q f [])).
      cbn [pad_code modfunc_body].
      eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
      eapply rt_trans; [apply const_rule |].
      eapply rt_trans; [apply relop_rule |]. rewrite positive_width, Hpositive by exact Hwidth.
      exact (select_branch q q f pad_body [] [] false (rt_refl _ _ _)).
  - assert ((0 <? w) = true) as Hpositive by (apply Z.ltb_lt; lia).
    set (f := Build_frame [zword w] inst).
    destruct (emit_byte q f Byte.x20 Hr) as [mid [Hemit_out Hemit_run]].
    destruct (IH mid f (w - 1) (proj1 Hemit_out) ltac:(lia) ltac:(lia))
      as [q' [Hpad_out Hpad_run]].
    exists q'. split.
    + exact (emitted_then q mid q' [Byte.x20] (List.repeat Byte.x20 n) Hemit_out Hpad_out).
    + eapply (Steps.invoke_native (fst q) (snd q) (fst q') (snd q') caller inst pad 4%N
        [i32_type] [] [] [] (modfunc_body pad_code) [zword w] [] f); try reflexivity.
      * exact (proj1 (proj2 (Hstore q Hr))).
      * change (reduce_trans (at_code q f (run_code [] (modfunc_body pad_code))) (at_code q' f [])).
        cbn [pad_code modfunc_body].
        eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
        eapply rt_trans; [apply const_rule |].
        eapply rt_trans; [apply relop_rule |]. rewrite positive_width, Hpositive by exact Hwidth.
        apply (select_branch q q' f pad_body [] [] true).
        change (reduce_trans (at_code q f (run_code [] pad_body)) (at_code q' f [])).
        cbn [pad_body].
        eapply rt_trans; [apply const_rule |].
        eapply rt_trans.
        -- exact (Steps.prefix_call q mid f 4%N emit [] [zword 32] []
              (to_e_list (List.skipn 2 pad_body)) Hemit Hemit_run).
        -- change (reduce_trans (at_code mid f
             (run_code [] [BI_local_get 0%N; literal 1; binop BOI_sub; BI_call 5%N]))
             (at_code q' f [])).
           eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
           eapply rt_trans; [apply const_rule |].
           eapply rt_trans; [apply bin_rule; reflexivity |].
           rewrite dec_width by exact Hwidth.
           exact (Steps.prefix_call mid q' f 5%N pad [] [zword (w - 1)] [] [] Hpad Hpad_run).
Qed.

Definition recursive_field :=
  [BI_local_get 0%N; literal 10; binop (BOI_div SX_U);
   BI_local_get 1%N; literal 1; binop BOI_sub; BI_call 6%N].
Definition initial_pad :=
  [BI_local_get 1%N; literal 1; binop BOI_sub; BI_call 5%N].
Definition final_digit :=
  [BI_local_get 0%N; literal 10; binop (BOI_rem SX_U); literal 48; binop BOI_add;
   BI_call 4%N].

Lemma initial_pad_runs q w n :
  ready q -> -19 <= w <= 7 ->
  exists mid, emitted q mid (List.repeat Byte.x20 (Z.to_nat (w - 1))) /\
    reduce_trans (at_code q (Build_frame [zword n; zword w] inst) (to_e_list initial_pad))
                 (at_code mid (Build_frame [zword n; zword w] inst) []).
Proof.
  intros Hr Hw. set (f := Build_frame [zword n; zword w] inst).
  destruct (pad_bytes (Z.to_nat (w - 1)) q f (w - 1) Hr ltac:(lia) eq_refl)
    as [mid [Hout Hrun]].
  exists mid. split; [exact Hout |].
  change (reduce_trans (at_code q f (run_code [] initial_pad)) (at_code mid f [])).
  cbn [initial_pad].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply bin_rule; reflexivity |].
  rewrite dec_width by lia.
  exact (Steps.prefix_call q mid f 5%N pad [] [zword (w - 1)] [] [] Hpad Hrun).
Qed.

Lemma field_with_branch q caller w n leading :
  ready q -> -19 <= w <= 7 -> 0 <= n < 4294967296 ->
  (exists mid, emitted q mid leading /\
    reduce_trans
      (at_code q (Build_frame [zword n; zword w] inst)
         (to_e_list (if n <? 10 then initial_pad else recursive_field)))
      (at_code mid (Build_frame [zword n; zword w] inst) [])) ->
  exists q', emitted q q' (leading ++ [decimal_byte n]) /\
    reduce_trans (at_code q caller (invocation field [zword n; zword w]))
                 (at_code q' caller []).
Proof.
  intros Hr Hw Hn [mid [Hout Hrun]].
  set (f := Build_frame [zword n; zword w] inst) in *.
  destruct (emit_byte mid f (decimal_byte n) (proj1 Hout)) as [q' [Hfinal Hdigit]].
  exists q'. split; [eapply emitted_then; eassumption |].
  eapply (Steps.invoke_native (fst q) (snd q) (fst q') (snd q') caller inst field 5%N
        [i32_type; i32_type] [] [] [] (modfunc_body field_code) [zword n; zword w] [] f);
    try reflexivity.
  - exact (proj2 (proj2 (Hstore q Hr))).
  - change (reduce_trans (at_code q f (run_code [] (modfunc_body field_code))) (at_code q' f [])).
    cbn [field_code modfunc_body].
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply relop_rule |]. rewrite large_digit by exact Hn.
    eapply rt_trans with (y := at_code mid f (to_e_list final_digit)).
    + apply (select_branch q mid f recursive_field initial_pad final_digit (negb (n <? 10))).
      destruct (n <? 10); exact Hrun.
    + change (reduce_trans (at_code mid f (run_code [] final_digit)) (at_code q' f [])).
      cbn [final_digit].
      eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
      eapply rt_trans; [apply const_rule |].
      eapply rt_trans; [apply bin_rule, rem10; exact Hn |].
      eapply rt_trans; [apply const_rule |].
      eapply rt_trans; [apply add_rule |].
      rewrite add_ascii. rewrite <- (digit_word n) in Hdigit.
      exact (Steps.prefix_call mid q' f 4%N emit [] [zword (48 + n mod 10)] [] [] Hemit Hdigit).
Qed.

Lemma field_bytes extra : forall q caller w n,
  ready q -> -19 + Z.of_nat extra <= w <= 7 ->
  0 <= n < 4294967296 -> n < 10 ^ Z.of_nat (S extra) ->
  exists q', emitted q q' (decimal_field (S extra) w n) /\
    reduce_trans (at_code q caller (invocation field [zword n; zword w]))
                 (at_code q' caller []).
Proof.
  induction extra as [| extra IH]; intros q caller w n Hr Hwidth Hn Hdigits.
  - change (n < 10) in Hdigits.
    assert ((n <? 10) = true) as Hsmall by now apply Z.ltb_lt.
    cbn [decimal_field].
    eapply field_with_branch; try assumption; try lia.
    rewrite Hsmall. apply initial_pad_runs; [exact Hr | lia].
  - change (exists q', emitted q q'
      ((if n <? 10 then List.repeat Byte.x20 (Z.to_nat (w - 1))
        else decimal_field (S extra) (w - 1) (n / 10)) ++ [decimal_byte n]) /\
      reduce_trans (at_code q caller (invocation field [zword n; zword w])) (at_code q' caller [])).
    eapply field_with_branch; try assumption; try lia.
    destruct (n <? 10) eqn:Hsmall.
    + apply initial_pad_runs; [exact Hr | lia].
    + set (f := Build_frame [zword n; zword w] inst).
      assert (0 <= n / 10 < 4294967296) as Hquot.
      { split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia. }
      assert (n / 10 < 10 ^ Z.of_nat (S extra)) as Hquot_digits.
      { apply Z.div_lt_upper_bound; [lia |].
        rewrite (Nat2Z.inj_succ (S extra)), Z.pow_succ_r in Hdigits by lia. exact Hdigits. }
      destruct (IH q f (w - 1) (n / 10) Hr ltac:(lia) Hquot Hquot_digits)
        as [mid [Hout Hrun]].
      exists mid. split; [exact Hout |].
      change (reduce_trans (at_code q f (run_code [] recursive_field)) (at_code mid f [])).
      cbn [recursive_field].
      eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
      eapply rt_trans; [apply const_rule |].
      eapply rt_trans; [apply bin_rule, div10; exact Hn |].
      eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
      eapply rt_trans; [apply const_rule |].
      eapply rt_trans; [apply bin_rule; reflexivity |].
      rewrite dec_width by lia.
      exact (Steps.prefix_call q mid f 6%N field [] [zword (n / 10); zword (w - 1)] [] []
        Hfield Hrun).
Qed.

End Printing.

Section Witness.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.
(* Non-vacuity of `linkable`: a concrete store links both modules. *)
Definition wc_inst0 :=
  Build_moduleinst (mod_types wc_module) [4%N; 5%N; 13%N; 8%N; 9%N; 10%N; 11%N; 12%N]
    [] [] [] [] [] [].
Definition store0 : store_record :=
  Root.witness_store_with
    [FC_func_native count_type wc_inst0 count_code;
     FC_func_native (Tf [i32_type] []) wc_inst0 emit_code;
     FC_func_native (Tf [i32_type] []) wc_inst0 pad_code;
     FC_func_native (Tf [i32_type; i32_type] []) wc_inst0 field_code;
     FC_func_native (Tf [] []) wc_inst0 start_code;
     FC_func_native (Tf [] []) wc_inst0 (Build_module_func 2%N [] [])].

End Witness.

Lemma artifacts_linkable {hfc : host_function_class} {memory : BlockUpdateMemory} :
  @linkable hfc memory Root.root_module wc_module.
Proof.
  exists store0, Root.witness_inst, wc_inst0, 0%N, 4%N, 8%N.
  split; [| split; [| split]].
  - split; [reflexivity |].
    exists [0%N; 1%N; 2%N; 3%N], [4%N; 5%N; 6%N; 7%N]. split; [reflexivity |]. split.
    + cbn [Root.root_module mod_imports].
      repeat (apply Forall2_cons; [split | ]).
      { exists 0%N, Root.read_type, (FC_func_native Root.read_type Root.witness_inst Root.read_code).
        repeat split; reflexivity. }
      { unfold root_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      { exists 1%N, Root.write_type, (FC_func_native Root.write_type Root.witness_inst Root.write_code).
        repeat split; reflexivity. }
      { unfold root_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      { exists 0%N, Root.read_type, (FC_func_native Root.read_type Root.witness_inst Root.count_code).
        repeat split; reflexivity. }
      { unfold root_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      { exists 2%N, Root.arg_byte_type, (FC_func_native Root.arg_byte_type Root.witness_inst Root.byte_code).
        repeat split; reflexivity. }
      { unfold root_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      apply Forall2_nil.
    + repeat constructor; eexists; split; reflexivity.
  - split; [reflexivity |].
    exists [4%N; 5%N; 13%N], [8%N; 9%N; 10%N; 11%N; 12%N]. split; [reflexivity |]. split.
    + cbn [wc_module mod_imports].
      repeat (apply Forall2_cons; [split | ]).
      { exists 0%N, Root.read_type, (FC_func_native Root.read_type Root.witness_inst Root.read_code).
        repeat split; reflexivity. }
      { unfold wc_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      { exists 1%N, Root.write_type, (FC_func_native Root.write_type Root.witness_inst Root.write_code).
        repeat split; reflexivity. }
      { unfold wc_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      { exists 2%N, (Tf [] []), (FC_func_native (Tf [] []) wc_inst0 (Build_module_func 2%N [] [])).
        repeat split; reflexivity. }
      { unfold wc_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      apply Forall2_nil.
    + repeat constructor; eexists; split; reflexivity.
  - exists 4%N. split; [left; reflexivity | reflexivity].
  - exists 3%N. split; [left; reflexivity | split; reflexivity].
Qed.

Lemma count_accepted : WcContract.accepted artifact_bytes wc_bytes.
Proof.
  exists Root.root_module, wc_module.
  split; [exact Root.root_decodes |]. split; [exact wc_decodes |].
  intros hfc memory runtime. split; [apply artifacts_linkable |].
  intros stdin ready root_inst wc_inst adapter_read root_read entry
    Hhost Hlinked Hroot Hwc q f Hready _.
  destruct (@count_returns_counts hfc memory runtime stdin ready root_inst wc_inst
           adapter_read root_read entry Hhost Hlinked Hroot Hwc q f Hready) as [q' [_ Hrun]].
  now exists q'.
Qed.

Section Command.
Local Opaque decimal_field.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma typed_links_weaken s m inst a b :
  (forall modn name address, a modn name address -> b modn name address) ->
  linked s m inst a -> linked s m inst b.
Proof.
  intros Himp [Htypes [imports [own [Hfuncs [Himports Hown]]]]].
  split; [exact Htypes |].
  exists imports, own. split; [exact Hfuncs | split; [| exact Hown]].
  clear Hfuncs.
  induction Himports as [| imp addr imps addresses [Htyped Hbind] Htail IH].
  - constructor.
  - constructor; [split; [exact Htyped | now apply Himp] | exact IH].
Qed.

Lemma root_stdio_linked s inst read write :
  linked s Root.root_module inst (root_stdio_imports read write) ->
  RootContract.linked s Root.root_module inst (RootContract.root_imports read write).
Proof.
  intros [Htypes [imports [own [Hfuncs [Himports Hown]]]]].
  split; [exact Htypes |].
  exists imports, own. split; [exact Hfuncs | split; [| exact Hown]].
  clear Hfuncs.
  induction Himports as [| imp addr imps adds [[ix [ty [fn [Hdesc _]]]] [Hr Hw]] Htail IH].
  - constructor.
  - constructor; [| exact IH]. split; [now exists ix |].
    intro Hm. split; [exact (Hr Hm) | exact (Hw Hm)].
Qed.

Lemma formatter_addresses s inst read write start :
  linked s wc_module inst (wc_stdio_imports read write) ->
  exported wc_module inst "_start" start ->
  exists emit pad field,
    lookup_N (inst_funcs inst) 1%N = Some write /\
    lookup_N (inst_funcs inst) 4%N = Some emit /\
    lookup_N (inst_funcs inst) 5%N = Some pad /\
    lookup_N (inst_funcs inst) 6%N = Some field /\
    lookup_N (inst_funcs inst) 7%N = Some start.
Proof.
  intros [_ [imps [own [Hfuncs [Himports Hown]]]]] [index [Hin Hstart]].
  destruct Hin as [Hin | [Hin | []]]; [discriminate Hin |].
  injection Hin as <-.
  destruct (forall2_left _ _ _ 1 _ Himports eq_refl) as [w [Hw [_ [_ Hresolve]]]].
  specialize (Hresolve eq_refl eq_refl). subst w.
  assert (Hlen : List.length imps = 3%nat)
    by (symmetry; exact (Forall2_length Himports)).
  destruct (forall2_left _ _ _ 1 _ Hown eq_refl) as [emit [Hemit _]].
  destruct (forall2_left _ _ _ 2 _ Hown eq_refl) as [pad [Hpad _]].
  destruct (forall2_left _ _ _ 3 _ Hown eq_refl) as [field [Hfield _]].
  rewrite Hfuncs in Hstart |- *.
  exists emit, pad, field. repeat split; try assumption.
  - exact (lookup_import _ _ 1 _ Hw).
  - change (lookup_N (imps ++ own) (N.of_nat (3 + 1)) = Some emit).
    unfold lookup_N. rewrite Nat2N.id, nth_error_app2 by lia. now rewrite Hlen.
  - change (lookup_N (imps ++ own) (N.of_nat (3 + 2)) = Some pad).
    unfold lookup_N. rewrite Nat2N.id, nth_error_app2 by lia. now rewrite Hlen.
  - change (lookup_N (imps ++ own) (N.of_nat (3 + 3)) = Some field).
    unfold lookup_N. rewrite Nat2N.id, nth_error_app2 by lia. now rewrite Hlen.
Qed.

Lemma native_slot s inst resolve k a code ty :
  linked s wc_module inst resolve ->
  lookup_N (inst_funcs inst) (N.of_nat (3 + k)) = Some a ->
  nth_error (mod_funcs wc_module) k = Some code ->
  lookup_N (mod_types wc_module) (modfunc_type code) = Some ty ->
  lookup_N (s_funcs s) a = Some (FC_func_native ty inst code).
Proof.
  intros [_ [imps [own [Hfuncs [Himports Hown]]]]] Hidx Hcode Hty.
  rewrite Hfuncs in Hidx.
  assert (Hlen : List.length imps = 3%nat)
    by (symmetry; exact (Forall2_length Himports)).
  apply (lookup_own _ _ 3 k) in Hidx; [| exact Hlen].
  destruct (forall2_right _ _ _ k _ Hown Hidx) as [fn [Hfn [sig [Hsig Hstore]]]].
  rewrite Hcode in Hfn. injection Hfn as <-.
  rewrite Hty in Hsig. injection Hsig as <-. exact Hstore.
Qed.

Lemma wc_start_sequence (q after_count after_lines after_space after_bytes final : machine)
    caller inst count start emit field lines bytes :
  lookup_N (s_funcs (snd q)) start = Some (FC_func_native (Tf [] []) inst start_code) ->
  lookup_N (inst_funcs inst) 3%N = Some count ->
  lookup_N (inst_funcs inst) 4%N = Some emit ->
  lookup_N (inst_funcs inst) 6%N = Some field ->
  let f := Build_frame [zword 0%Z] inst in
  let out_frame := Build_frame [word bytes] inst in
  reduce_trans (at_code q f (invocation count []))
               (at_code after_count f (v_to_e_list [word lines; word bytes])) ->
  reduce_trans (at_code after_count out_frame (invocation field [word lines; zword 7%Z]))
               (at_code after_lines out_frame []) ->
  reduce_trans (at_code after_lines out_frame (invocation emit [zword 32%Z]))
               (at_code after_space out_frame []) ->
  reduce_trans (at_code after_space out_frame (invocation field [word bytes; zword 7%Z]))
               (at_code after_bytes out_frame []) ->
  reduce_trans (at_code after_bytes out_frame (invocation emit [zword 10%Z]))
               (at_code final out_frame []) ->
  reduce_trans (at_code q caller (invocation start [])) (at_code final caller []).
Proof.
  intros Hbody Hcount_idx Hem Hf f out_frame Hcount_run Hlines_run Hspace_run Hbytes_run Hnewline_run.
  eapply (Steps.invoke_native (fst q) (snd q) (fst final) (snd final) caller inst start 2%N
      [] [] [i32_type] [zword 0%Z] (modfunc_body start_code) [] [] out_frame);
    try reflexivity; [exact Hbody |].
  set (after_first_field := [literal 32; BI_call 4%N; BI_local_get 0%N; literal 7; BI_call 6%N;
                             literal 10; BI_call 4%N]).
  set (after_separator := [BI_local_get 0%N; literal 7; BI_call 6%N; literal 10; BI_call 4%N]).
  set (after_second_field := [literal 10; BI_call 4%N]).
  set (after_local := literal 7 :: BI_call 6%N :: after_first_field).
  eapply rt_trans with
      (y := at_code after_count f (run_code [word bytes; word lines] (BI_local_set 0%N :: after_local))).
  + exact (Steps.prefix_call q after_count f 3%N count [] [] [word lines; word bytes]
      (to_e_list (BI_local_set 0%N :: after_local)) Hcount_idx Hcount_run).
  + eapply rt_trans with (y := at_code after_count out_frame (run_code [word lines] after_local)).
    { apply set_rule with (j := 0%N); [apply Nat.lt_0_succ | reflexivity]. }
    unfold after_local.
    eapply rt_trans with
      (y := at_code after_count out_frame (run_code [zword 7%Z; word lines] (BI_call 6%N :: after_first_field))).
    { apply const_rule. }
    eapply rt_trans with (y := at_code after_lines out_frame (run_code [] after_first_field)).
    {
      exact (Steps.prefix_call after_count after_lines out_frame 6%N field []
        [word lines; zword 7%Z] [] (to_e_list after_first_field) Hf Hlines_run).
    }
    change (reduce_trans (at_code after_lines out_frame (run_code [] (literal 32 :: BI_call 4%N :: after_separator)))
      (at_code final out_frame [])).
    eapply rt_trans with
      (y := at_code after_lines out_frame (run_code [zword 32%Z] (BI_call 4%N :: after_separator))).
    { apply const_rule. }
    eapply rt_trans with (y := at_code after_space out_frame (run_code [] after_separator)).
    {
      exact (Steps.prefix_call after_lines after_space out_frame 4%N emit [] [zword 32%Z]
        [] (to_e_list after_separator) Hem Hspace_run).
    }
    unfold after_separator.
    eapply rt_trans with
      (y := at_code after_space out_frame (run_code [word bytes]
            (literal 7 :: BI_call 6%N :: after_second_field))).
    { apply get_rule with (j := 0%N). reflexivity. }
    eapply rt_trans with
      (y := at_code after_space out_frame (run_code [zword 7%Z; word bytes]
            (BI_call 6%N :: after_second_field))).
    { apply const_rule. }
    eapply rt_trans with (y := at_code after_bytes out_frame (run_code [] after_second_field)).
    {
      exact (Steps.prefix_call after_space after_bytes out_frame 6%N field []
        [word bytes; zword 7%Z] [] (to_e_list after_second_field) Hf Hbytes_run).
    }
    unfold after_second_field.
    eapply rt_trans with (y := at_code after_bytes out_frame (run_code [zword 10%Z] [BI_call 4%N])).
    { apply const_rule. }
    exact (Steps.prefix_call after_bytes final out_frame 4%N emit [] [zword 10%Z] [] [] Hem Hnewline_run).
Qed.

Lemma wc_prints_counts : prints_counts Root.root_module wc_module.
Proof.
  intros stdin stdout ready root_inst inst adapter_read adapter_write read write count start
    Hread Hwrite Hlinked Hr_exp Hw_exp Hcount Hstart q caller Hr Hbound.
  set (ready_count := fun state => ready state /\ stdout (fst state) = stdout (fst q)).
  assert (stdin_host stdin ready_count adapter_read) as Hcount_read.
  {
    intros state [Hready Hout].
    destruct (Hread state Hready) as [next [Hnext [Hin [Hsame Hrun]]]].
    exists next. split; [split; [exact Hnext | congruence] | auto].
  }
  assert (forall state, ready_count state ->
    linked (snd state) Root.root_module root_inst (root_imports adapter_read) /\
    linked (snd state) wc_module inst (wc_imports read)) as Hcount_linked.
  {
    intros state [Hready _]. destruct (Hlinked state Hready) as [Hroot Hwc].
    split.
    - eapply typed_links_weaken; [| exact Hroot]. intros m name addr [H _]. exact H.
    - eapply typed_links_weaken; [| exact Hwc]. intros m name addr [H _]. exact H.
  }
  set (f := Build_frame [zword 0%Z] inst).
  destruct (@count_returns_counts hfc memory runtime stdin ready_count root_inst inst
    adapter_read read count Hcount_read Hcount_linked Hr_exp Hcount q f
    (conj Hr eq_refl)) as [after_count [[Hcr Hcout] Hcount_run]].
  destruct (formatter_addresses _ _ _ _ _ (proj2 (Hlinked q Hr)) Hstart)
    as [emit [pad [field [Hw [Hem [Hp [Hf Hs]]]]]]].
  assert (forall state, ready state ->
    lookup_N (s_funcs (snd state)) emit = Some (FC_func_native (Tf [i32_type] []) inst emit_code) /\
    lookup_N (s_funcs (snd state)) pad = Some (FC_func_native (Tf [i32_type] []) inst pad_code) /\
    lookup_N (s_funcs (snd state)) field =
      Some (FC_func_native (Tf [i32_type; i32_type] []) inst field_code)) as Hstore.
  {
    intros state Hready. pose proof (proj2 (Hlinked state Hready)) as Hwc.
    split; [eapply (native_slot _ _ _ 1); [exact Hwc | exact Hem | reflexivity | reflexivity] |].
    split; [eapply (native_slot _ _ _ 2); [exact Hwc | exact Hp | reflexivity | reflexivity] |].
    eapply (native_slot _ _ _ 3); [exact Hwc | exact Hf | reflexivity | reflexivity].
  }
  assert (stdout_host stdout ready write) as Houtput.
  {
    intros state b Hready.
    destruct (Hwrite state b Hready) as [next [Hnext [Hout Hrun]]].
    exists next. split; [exact Hnext | split; [exact Hout |]].
    intro frame.
    eapply (Root.root_write_forwards (snd state) root_inst adapter_read adapter_write write).
    - apply root_stdio_linked, (proj1 (Hlinked state Hready)).
    - exact Hw_exp.
    - exact Hrun.
  }
  set (lines := fst (counts (stdin (fst q)))) in *.
  set (bytes := snd (counts (stdin (fst q)))) in *.
  assert (lines <= bytes)%nat as Hlines.
  {
    unfold lines, bytes, counts. cbn [fst snd].
    generalize (stdin (fst q)). clear.
    intro input. induction input as [| b rest IH]; cbn [List.filter List.length].
    - apply Nat.le_refl.
    - destruct (Byte.eqb Byte.x0a b); cbn [List.length]; lia.
  }
  assert (0 <= Z.of_nat bytes < 4294967296)%Z as Hbytes.
  { exact (conj (Nat2Z.is_nonneg bytes) Hbound). }
  clear Hbound.
  assert (0 <= Z.of_nat lines < 4294967296)%Z as Hlc by lia.
  pose proof (field_bytes stdout ready inst write emit pad field Hstore Hw Hem Hp Hf Houtput
    9 after_count (Build_frame [word bytes] inst) 7 (Z.of_nat lines) Hcr ltac:(lia) Hlc ltac:(lia))
    as [after_lines [[Hlr Hlout] Hlines_run]].
  pose proof (emit_byte stdout ready inst write emit pad field Hstore Hw Houtput
    after_lines (Build_frame [word bytes] inst) Byte.x20 Hlr) as [after_space [[Hsr Hsout] Hspace_run]].
  pose proof (field_bytes stdout ready inst write emit pad field Hstore Hw Hem Hp Hf Houtput
    9 after_space (Build_frame [word bytes] inst) 7 (Z.of_nat bytes) Hsr ltac:(lia) Hbytes ltac:(lia))
    as [after_bytes [[Hbr Hbout] Hbytes_run]].
  pose proof (emit_byte stdout ready inst write emit pad field Hstore Hw Houtput
    after_bytes (Build_frame [word bytes] inst) Byte.x0a Hbr) as [final [[_ Hfout] Hnewline_run]].
  exists final. split.
  - assert (lookup_N (inst_funcs inst) 3%N = Some count) as Hcount_idx.
    { destruct Hcount as [idx [[Hin | [Hin | []]] Hlookup]]; [| discriminate Hin].
      now injection Hin as <-. }
    eapply (wc_start_sequence q after_count after_lines after_space after_bytes final
      caller inst count start emit field lines bytes).
    + eapply (native_slot _ _ _ 4); [exact (proj2 (Hlinked q Hr)) | exact Hs | reflexivity | reflexivity].
    + exact Hcount_idx.
    + exact Hem.
    + exact Hf.
    + exact Hcount_run.
    + exact Hlines_run.
    + exact Hspace_run.
    + exact Hbytes_run.
    + exact Hnewline_run.
  - change (stdout (fst final) = stdout (fst q) ++
      (decimal_field 10 7 (Z.of_nat lines) ++ [Byte.x20] ++
       decimal_field 10 7 (Z.of_nat bytes) ++ [Byte.x0a])).
    change (stdout (fst after_lines) =
      stdout (fst after_count) ++ decimal_field 10 7 (Z.of_nat lines)) in Hlout.
    change (stdout (fst after_bytes) =
      stdout (fst after_space) ++ decimal_field 10 7 (Z.of_nat bytes)) in Hbout.
    (* Use an abstract list equality so the kernel need not expand the
       decimal algorithm to rearrange the four output chunks. *)
    assert (forall (prefix a b c d : list Byte.byte),
      (((prefix ++ a) ++ b) ++ c) ++ d = prefix ++ a ++ b ++ c ++ d) as Happend.
    { intros. now rewrite <- !List.app_assoc. }
    rewrite Hfout, Hbout, Hsout, Hlout, Hcout.
    exact (Happend (stdout (fst q)) (decimal_field 10 7 (Z.of_nat lines))
      [Byte.x20] (decimal_field 10 7 (Z.of_nat bytes)) [Byte.x0a]).
Qed.

End Command.

Theorem artifact_accepted : WcContract.command_accepted artifact_bytes wc_bytes adapter_bytes.
Proof.
  split; [exact count_accepted |].
  exists Root.root_module, wc_module. refine (ex_intro _ _ _).
  split; [exact Root.root_decodes |]. split; [exact wc_decodes |].
  split; [vm_compute; reflexivity |].
  intros hfc memory runtime. apply wc_prints_counts.
Qed.

Print Assumptions artifact_accepted.
