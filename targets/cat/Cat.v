From Stdlib Require Import List NArith ZArith Lia Strings.Byte Strings.String
  Relations.Relation_Operators Arith.Wf_nat.
From Wasm Require Import binary_format_parser opsem.
From Wasm Require instantiation_func interp_instantiate_sound properties.
From RootIO Require Import ArtifactBytes Steps Root.
From Specs Require Import RootContract CatContract.

Import ListNotations RootContract.
Local Open Scope string_scope.
Local Open Scope list_scope.

Module I32 := Wasm_int.Int32.
Definition literal n := BI_const_num (VAL_int32 (I32.repr n)).
Definition get_byte := BI_local_get 0%N.
Definition set_byte := BI_local_set 0%N.
Definition compare_i32 op := BI_relop T_i32 (Relop_i op).
Definition empty_block := BT_valtype None.
Definition result_block := BT_valtype (Some word_type).

Definition after_write := [BI_br_if 1%N; BI_drop; BI_br 0%N].
Definition write_path := [literal 1; get_byte; BI_call 1%N] ++ after_write.
Definition classify_path :=
  [get_byte; literal (-1); compare_i32 ROI_ne;
   get_byte; literal 255; compare_i32 (ROI_gt SX_U); BI_br_if 1%N; BI_drop] ++ write_path.
Definition loop_body := [BI_call 0%N; set_byte] ++ classify_path.
Definition copy_loop := BI_loop empty_block loop_body.
Definition copy_body := [BI_block result_block [copy_loop; BI_unreachable]].
Definition copy_code := Build_module_func 0%N [word_type] copy_body.
Definition start_type := Tf [] [].
Definition start_code :=
  Build_module_func 2%N [] [BI_call 3%N; BI_if empty_block [BI_call 2%N; BI_unreachable] []].
Definition cat_module :=
  Build_module [read_type; write_type; start_type] [copy_code; start_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root") (byte_name "read_byte") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "write_byte") (MID_func 1%N);
     Build_module_import (byte_name "root_host") (byte_name "fail") (MID_func 2%N)]
    [Build_module_export (byte_name "copy") (MED_func 3%N);
     Build_module_export (byte_name "_start") (MED_func 4%N)].

Lemma cat_decodes : run_parse_module cat_bytes = Some cat_module.
Proof. vm_compute. reflexivity. Qed.

Notation ReadByte := RootContract.NextByte.
Notation EndOfInput := RootContract.EndOfInput.
Notation ReadError := RootContract.ReadError.
Definition byte_word b := I32.repr (Z.of_N (Byte.to_N b)).
Definition read_word r := I32.repr (RootContract.read_result r).
Definition status_word (failed : bool) := if failed then I32.one else I32.zero.
Definition write_word failed := I32.repr (RootContract.write_result (negb failed)).
Definition admin_word n := v_to_e (word n).
Definition slot inst n := Build_frame [word n] inst.

Lemma write_word_status failed : write_word failed = status_word failed.
Proof. destruct failed; reflexivity. Qed.

Lemma read_ne_eof r :
  app_relop (Relop_i ROI_ne) (VAL_int32 (read_word r)) (VAL_int32 (I32.repr (-1))) =
  match r with EndOfInput => false | _ => true end.
Proof. destruct r as [b | |]; [destruct b | |]; reflexivity. Qed.

Lemma read_gt_byte r :
  app_relop (Relop_i (ROI_gt SX_U)) (VAL_int32 (read_word r)) (VAL_int32 (I32.repr 255)) =
  match r with ReadByte _ => false | _ => true end.
Proof. destruct r as [b | |]; [destruct b | |]; reflexivity. Qed.

(* Inverting `linked` and `exported` for the decoded module. *)
Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

Lemma cat_linked_shape (s : store_record) inst root_read root_write :
  linked s cat_module inst (cat_imports root_read root_write) ->
  exists fail copy start,
    inst_funcs inst = [root_read; root_write; fail; copy; start] /\
    lookup_N (s_funcs s) copy = Some (FC_func_native read_type inst copy_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]].
  cbn [mod_imports mod_funcs cat_module] in Himports, Hown.
  invert_forall2.
  cbn [imp_module imp_name] in *.
  match goal with
  | H1 : (exists _, _) /\ cat_imports _ _ _ (byte_name "read_byte") ?a,
    H2 : (exists _, _) /\ cat_imports _ _ _ (byte_name "write_byte") ?b |- _ =>
      destruct H1 as [_ H1]; destruct H2 as [_ H2];
      pose proof (proj1 (H1 eq_refl) eq_refl); pose proof (proj2 (H2 eq_refl) eq_refl); subst a b
  end.
  match goal with
  | H1 : exists _, _ /\ lookup_N _ ?c = Some (FC_func_native _ _ copy_code),
    H2 : exists _, _ /\ lookup_N _ ?t = Some (FC_func_native _ _ start_code),
    H3 : (exists _, _) /\ cat_imports _ _ _ (byte_name "fail") ?x |- _ =>
      destruct H1 as [t1 [Ht1 Hc]]; cbn in Ht1; injection Ht1 as <-;
      exists x, c, t; split; assumption
  end.
Qed.

Lemma cat_export_copy inst entry :
  exported cat_module inst "copy" entry ->
  lookup_N (inst_funcs inst) 3%N = Some entry.
Proof.
  intros [index [Hin Hlookup]].
  destruct Hin as [Heq | [Heq | []]].
  - injection Heq as <-. exact Hlookup.
  - vm_compute in Heq. discriminate.
Qed.

(* root's witness store from Root.v, extended with cat's functions at 8 and
   9 and a stand-in for root_host.fail at 10. *)
Definition witness_cat_inst :=
  Build_moduleinst [read_type; write_type; start_type] [4%N; 5%N; 10%N; 8%N; 9%N]
    [] [] [] [] [] [].

Definition witness_cat_store : store_record :=
  witness_store_with
    [FC_func_native read_type witness_cat_inst copy_code;
     FC_func_native start_type witness_cat_inst start_code;
     FC_func_native start_type witness_cat_inst start_code].

Lemma cat_is_linkable : cat_linkable root_module cat_module.
Proof.
  destruct witness_exports as [Hread [Hwrite _]].
  exists witness_cat_store, witness_inst, witness_cat_inst, 0%N, 1%N, 4%N, 5%N, 8%N.
  split.
  - eapply linked_weaken; [| apply witness_linked].
    intros module_name import_name address [Hrw _]. exact Hrw.
  - split; [| split; [exact Hread | split; [exact Hwrite |]]].
    + split; [reflexivity |].
      exists [4%N; 5%N; 10%N], [8%N; 9%N]. split; [reflexivity |]. split.
      * apply Forall2_cons;
          [split; [eexists; reflexivity | intros _; split; intro Hname;
            [reflexivity | vm_compute in Hname; discriminate]] |].
        apply Forall2_cons;
          [split; [eexists; reflexivity | intros _; split; intro Hname;
            [vm_compute in Hname; discriminate | reflexivity]] |].
        apply Forall2_cons;
          [split; [eexists; reflexivity | intro Hmodule; vm_compute in Hmodule; discriminate] |].
        apply Forall2_nil.
      * apply Forall2_cons; [eexists; split; reflexivity |].
        apply Forall2_cons; [eexists; split; reflexivity | apply Forall2_nil].
    + exists 3%N. split; [left; reflexivity | reflexivity].
Qed.

Lemma cat_start_links (s : store_record) inst root_read root_write start fail :
  command_linked s cat_module inst root_read root_write fail ->
  exported cat_module inst "_start" start ->
  exists copy,
    lookup_N (inst_funcs inst) 2%N = Some fail /\
    lookup_N (inst_funcs inst) 3%N = Some copy /\
    lookup_N (s_funcs s) start = Some (FC_func_native start_type inst start_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]] [index [Hin Hlookup]].
  destruct Hin as [Hin | [Hin | []]]; [discriminate Hin |].
  injection Hin as <-.
  cbn [cat_module mod_imports mod_funcs] in Himports, Hown.
  inversion Himports as [| ? read ? imports' _ Htail]; subst imports.
  inversion Htail as [| ? write ? imports'' _ Hlast]; subst imports'.
  inversion Hlast as [| ? fail' ? imports''' [_ [_ Hbind]] Hnil]; subst imports''.
  inversion Hnil; subst.
  specialize (Hbind eq_refl eq_refl). subst fail'.
  inversion Hown as [| ? copy ? own' _ Htail_own]; subst own.
  inversion Htail_own as [| ? start' ? own'' [ty [Hty Hstart]] Hnil_own]; subst own'.
  inversion Hnil_own; subst.
  rewrite Hfuncs in Hlookup |- *. cbn in Hlookup |- *. injection Hlookup as <-.
  change (Some start_type = Some ty) in Hty. injection Hty as <-.
  now exists copy.
Qed.

End Linking.

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma get_step q inst n prefix tail :
  reduce (fst q) (snd q) (slot inst n) (v_to_e_list prefix ++ AI_basic get_byte :: tail)
    (fst q) (snd q) (slot inst n) (v_to_e_list prefix ++ admin_word n :: tail).
Proof. apply local_get_step. reflexivity. Qed.

Lemma set_step q inst old n tail :
  reduce (fst q) (snd q) (slot inst old) (admin_word n :: AI_basic set_byte :: tail)
    (fst q) (snd q) (slot inst n) tail.
Proof.
  apply (local_set_step q (slot inst old) (slot inst n) 0%N (word n) (word old) [] tail);
    [reflexivity | cbn; lia | reflexivity].
Qed.

Lemma compare_step q f prefix a b op test tail :
  app_relop (Relop_i op) (VAL_int32 a) (VAL_int32 b) = test ->
  reduce (fst q) (snd q) f
    (v_to_e_list prefix ++ admin_word a :: admin_word b :: AI_basic (compare_i32 op) :: tail)
    (fst q) (snd q) f (v_to_e_list prefix ++ admin_word (wasm_bool test) :: tail).
Proof. apply relop_i32_step. Qed.

Lemma branch_true q f n status index tail :
  n <> I32.zero ->
  reduce (fst q) (snd q) f (admin_word status :: admin_word n :: AI_basic (BI_br_if index) :: tail)
    (fst q) (snd q) f (admin_word status :: AI_basic (BI_br index) :: tail).
Proof. apply (br_if_true_step q f [word status]). Qed.

Lemma branch_false_drop q f status index tail :
  reduce_trans (at_code q f (admin_word status :: admin_word I32.zero :: AI_basic (BI_br_if index) ::
    AI_basic BI_drop :: tail)) (at_code q f tail).
Proof.
  eapply step_then; [apply (br_if_false_step q f [word status]) |].
  apply one_step, (drop_step q f [] (word status)).
Qed.

Lemma call_one q q' f index address prefix args result tail :
  lookup_N (inst_funcs (f_inst f)) index = Some address ->
  reduce_trans (at_code q f (invocation address args))
               (at_code q' f [admin_word result]) ->
  reduce_trans (at_code q f (v_to_e_list prefix ++ v_to_e_list args ++ AI_basic (BI_call index) :: tail))
               (at_code q' f (v_to_e_list prefix ++ admin_word result :: tail)).
Proof. intros Hlink Hcall. exact (prefix_call q q' f index address prefix args [word result] tail Hlink Hcall). Qed.

Definition instr := AI_basic.
Definition loop_label body := AI_label 0 [instr copy_loop] body.
Definition done_label body := AI_label 1 [] (body ++ [instr BI_unreachable]).
Definition in_loop body := [done_label [loop_label body]].
Definition enter_loop := [done_label [instr copy_loop]].

Lemma lift_loop q f es q' f' es' :
  reduce_trans (at_code q f es) (at_code q' f' es') ->
  reduce_trans (at_code q f (in_loop es)) (at_code q' f' (in_loop es')).
Proof.
  apply (lift_run (LH_rec [] 1 [] (LH_rec [] 0 [instr copy_loop] (LH_base [] []) [instr BI_unreachable]) []) in_loop).
  intro body. simpl. now rewrite List.app_nil_r.
Qed.

Lemma unroll q f :
  reduce_trans (at_code q f enter_loop) (at_code q f (in_loop (to_e_list loop_body))).
Proof.
  apply (lift_run (LH_rec [] 1 [] (LH_base [] [instr BI_unreachable]) [])
    (fun code => [done_label code])).
  - intro code. unfold done_label. simpl. now rewrite ?List.app_nil_r.
  - apply one_step.
    eapply r_loop with (vs := []) (t1s := []) (t2s := []); reflexivity.
Qed.

Lemma repeat_loop q f :
  reduce_trans (at_code q f (in_loop [instr (BI_br 0%N)])) (at_code q f enter_loop).
Proof.
  apply (lift_run (LH_rec [] 1 [] (LH_base [] [instr BI_unreachable]) [])
    (fun code => [done_label code])).
  - intro code. unfold done_label. simpl. now rewrite ?List.app_nil_r.
  - apply one_step, r_simple.
    eapply rs_br with (vs := []) (lh := LH_base [] []); reflexivity.
Qed.

Lemma exit_loop q f status tail :
  reduce_trans (at_code q f (in_loop (admin_word status :: instr (BI_br 1%N) :: tail)))
               (at_code q f [admin_word status]).
Proof.
  apply one_step, r_simple.
  eapply rs_br with (vs := [admin_word status])
    (lh := LH_rec [] 0 [instr copy_loop] (LH_base [] tail) [instr BI_unreachable]).
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Definition read_status r := match r with EndOfInput => false | _ => true end.
Definition read_stops r := match r with ReadByte _ => false | _ => true end.
Definition after_classify := [BI_br_if 1%N; BI_drop] ++ write_path.

Lemma classify_read q inst r :
  reduce_trans (at_code q (slot inst (read_word r)) (to_e_list classify_path))
    (at_code q (slot inst (read_word r))
      (admin_word (status_word (read_status r)) ::
       admin_word (status_word (read_stops r)) :: to_e_list after_classify)).
Proof.
  cbn [classify_path to_e_list List.map List.app].
  eapply step_then.
  - apply (get_step q inst (read_word r) []).
  - eapply step_then.
    + apply (compare_step q (slot inst (read_word r)) []), read_ne_eof.
    + eapply step_then.
      * apply (get_step q inst (read_word r) [word (status_word (read_status r))]).
      * apply one_step.
        apply (compare_step q (slot inst (read_word r)) [word (status_word (read_status r))]),
          read_gt_byte.
Qed.

Section Linked.
Context (cat_inst root_inst : moduleinst).
Context (root_read root_write adapter_read adapter_write : funcaddr).
Context (cat_read_link : lookup_N (inst_funcs cat_inst) 0%N = Some root_read).
Context (cat_write_link : lookup_N (inst_funcs cat_inst) 1%N = Some root_write).
Context (root_read_export : exported root_module root_inst "read_byte" root_read).
Context (root_write_export : exported root_module root_inst "write_byte" root_write).
Context (stdin stdout : host_state -> list Byte.byte).

Definition good :=
  cat_linked root_module cat_module root_inst cat_inst
    adapter_read adapter_write root_read root_write.

Definition read_event q r q' : Prop :=
  good q /\ read_call stdin stdout adapter_read q r q'.

Definition write_event q b failed q' : Prop :=
  good q /\ write_call stdin stdout adapter_write q b (negb failed) q'.

Lemma call_root_read q r q' f :
  read_event q r q' ->
  reduce_trans (at_code q f (invocation root_read []))
               (at_code q' f [admin_word (read_word r)]).
Proof.
  intros [[Hroot _] [Hcall _]].
  exact (root_read_forwards (snd q) root_inst adapter_read adapter_write root_read
    Hroot root_read_export (fst q) (fst q') (snd q') (read_word r) Hcall f).
Qed.

Lemma call_root_write q b failed q' f :
  write_event q b failed q' ->
  reduce_trans (at_code q f (invocation root_write [word (byte_word b)]))
               (at_code q' f [admin_word (status_word failed)]).
Proof.
  intros [[Hroot _] [Hcall _]].
  rewrite <- write_word_status.
  exact (root_write_forwards (snd q) root_inst adapter_read adapter_write root_write
    Hroot root_write_export (fst q) (fst q') (snd q') (byte_word b) (write_word failed) Hcall f).
Qed.

Lemma read_iteration q q' old r :
  read_event q r q' ->
  reduce_trans (at_code q (slot cat_inst old) enter_loop)
    (at_code q' (slot cat_inst (read_word r))
      (in_loop (admin_word (status_word (read_status r)) ::
                admin_word (status_word (read_stops r)) :: to_e_list after_classify))).
Proof.
  intro Hread. eapply rt_trans; [apply unroll |].
  apply lift_loop.
  eapply rt_trans.
  - apply (call_one q q' (slot cat_inst old) 0%N root_read [] []).
    + exact cat_read_link.
    + apply call_root_read; exact Hread.
  - eapply step_then; [apply set_step | apply classify_read].
Qed.

Lemma write_iteration q mid next old b failed :
  read_event q (ReadByte b) mid ->
  write_event mid b failed next ->
  reduce_trans (at_code q (slot cat_inst old) enter_loop)
    (at_code next (slot cat_inst (byte_word b))
      (in_loop (admin_word I32.one :: admin_word (status_word failed) :: to_e_list after_write))).
Proof.
  intros Hread Hwrite. eapply rt_trans; [eapply read_iteration; exact Hread |].
  apply lift_loop.
  eapply rt_trans.
  - apply branch_false_drop.
  - eapply step_then.
    + apply (get_step mid cat_inst (byte_word b) [word I32.one]).
    + apply (call_one mid next (slot cat_inst (byte_word b)) 1%N root_write
        [word I32.one] [word (byte_word b)]).
      * exact cat_write_link.
      * apply call_root_write; exact Hwrite.
Qed.

Lemma finish_branch q f status tail :
  reduce_trans (at_code q f (in_loop (admin_word status :: admin_word I32.one ::
                                      instr (BI_br_if 1%N) :: tail)))
               (at_code q f [admin_word status]).
Proof.
  eapply rt_trans; [apply lift_loop, one_step, branch_true | apply exit_loop].
  discriminate.
Qed.

(* A host trace with the copied bytes and failure flag it determines. *)
Inductive transfer : machine -> list RootContract.read_event -> list bool ->
    list Byte.byte -> bool -> machine -> Prop :=
| TransferEnd q q' reads writes :
    read_event q EndOfInput q' -> transfer q (EndOfInput :: reads) writes [] false q'
| TransferReadError q q' reads writes :
    read_event q ReadError q' -> transfer q (ReadError :: reads) writes [] true q'
| TransferWriteError q mid q' b reads writes :
    read_event q (ReadByte b) mid -> write_event mid b true q' ->
    transfer q (ReadByte b :: reads) (false :: writes) [] true q'
| TransferByte q mid next q' b reads writes rest failed :
    read_event q (ReadByte b) mid -> write_event mid b false next ->
    transfer next reads writes rest failed q' ->
    transfer q (ReadByte b :: reads) (true :: writes) (b :: rest) failed q'.

Lemma serves_transfer q reads writes q' :
  serves stdin stdout adapter_read adapter_write good q reads writes q' ->
  exists copied failed, transfer q reads writes copied failed q'.
Proof.
  intro Hserves; induction Hserves as
    [q q' reads writes Hgood Hread | q q' reads writes Hgood Hread |
     q mid q' b reads writes Hgood Hread Hmid Hwrite |
     q mid next q' b reads writes Hgood Hread Hmid Hwrite Hrest IH].
  - exists [], false. apply TransferEnd. split; assumption.
  - exists [], true. apply TransferReadError. split; assumption.
  - exists [], true. apply TransferWriteError with (mid := mid); split; assumption.
  - destruct IH as [copied [failed Htransfer]].
    exists (b :: copied), failed.
    eapply TransferByte with (mid := mid) (next := next); [split | split | exact Htransfer];
      assumption.
Qed.

Definition copy_outcome (failed : bool) copied :=
  if failed then CatContract.Failed copied else CatContract.Copied copied.

Lemma transfer_matches_contract q reads writes copied failed q' :
  transfer q reads writes copied failed q' ->
  CatContract.copy_spec reads writes = Some (copy_outcome failed copied).
Proof.
  intro Htransfer; induction Htransfer; simpl; try reflexivity.
  rewrite IHHtransfer. destruct failed; reflexivity.
Qed.

Lemma transfer_exec q reads writes copied failed q' :
  transfer q reads writes copied failed q' ->
  forall old, exists last,
    reduce_trans (at_code q (slot cat_inst old) enter_loop)
                 (at_code q' (slot cat_inst last) [admin_word (status_word failed)]).
Proof.
  intro Htransfer; induction Htransfer as
    [q q' reads writes Hread | q q' reads writes Hread |
     q mid q' b reads writes Hread Hwrite |
     q mid next q' b reads writes rest failed Hread Hwrite Hrest IH]; intro old.
  - exists (read_word EndOfInput).
    eapply rt_trans; [eapply read_iteration; exact Hread | apply finish_branch].
  - exists (read_word ReadError).
    eapply rt_trans; [eapply read_iteration; exact Hread | apply finish_branch].
  - exists (byte_word b).
    eapply rt_trans; [eapply write_iteration; eassumption | apply finish_branch].
  - destruct (IH (byte_word b)) as [last Hrun]. exists last.
    eapply rt_trans; [eapply write_iteration; eassumption |].
    eapply rt_trans; [apply lift_loop, branch_false_drop |].
    eapply rt_trans; [apply repeat_loop | exact Hrun].
Qed.

Lemma transfer_streams q reads writes copied failed q' :
  transfer q reads writes copied failed q' ->
  stdout (fst q') = stdout (fst q) ++ copied /\
  (exists rest, stdin (fst q) = copied ++ rest) /\
  (failed = false -> stdin (fst q) = copied /\ stdin (fst q') = []).
Proof.
  intro Htransfer; induction Htransfer as
    [q q' reads writes Hread | q q' reads writes Hread |
     q mid q' b reads writes Hread Hwrite |
     q mid next q' b reads writes copied failed Hread Hwrite Hrest IH].
  - destruct Hread as [_ [_ [Hout [Hin Hin']]]].
    rewrite List.app_nil_r. repeat split; try assumption. now exists [].
  - destruct Hread as [_ [_ [Hout Hin]]].
    rewrite List.app_nil_r. split; [exact Hout |].
    split; [now exists (stdin (fst q)) | discriminate].
  - destruct Hread as [_ [_ [Hout Hin]]], Hwrite as [_ [_ [Hmid Hout']]].
    cbn in Hout'. rewrite List.app_nil_r in Hout' |- *. split; [congruence |].
    split; [now exists (stdin (fst q)) | discriminate].
  - destruct Hread as [_ [_ [Hout Hin]]], Hwrite as [_ [_ [Hin' Hout']]].
    cbn in Hout'.
    destruct IH as [Hcopied [[rest Hrest'] Hsuccess]].
    split.
    + rewrite Hcopied, Hout', Hout, <- List.app_assoc. reflexivity.
    + split.
      * exists rest. now rewrite Hin, <- Hin', Hrest'.
      * intro Hsuccess'. destruct (Hsuccess Hsuccess') as [Hinput Hempty].
        split; [now rewrite Hin, <- Hin', Hinput | exact Hempty].
Qed.

Lemma call_copy q caller entry reads writes copied failed q' :
  lookup_N (s_funcs (snd q)) entry = Some (FC_func_native read_type cat_inst copy_code) ->
  transfer q reads writes copied failed q' ->
  reduce_trans (at_code q caller (invocation entry []))
               (at_code q' caller [admin_word (status_word failed)]).
Proof.
  intros Hentry Htransfer.
  destruct (transfer_exec _ _ _ _ _ _ Htransfer I32.zero) as [last Hloop].
  apply (invoke_native (fst q) (snd q) (fst q') (snd q') caller cat_inst entry 0%N
    [] [word_type] [word_type] [word I32.zero] copy_body [] [word (status_word failed)]
    (slot cat_inst last)); try reflexivity; [exact Hentry |].
  eapply step_then; [| exact Hloop].
  eapply r_block with (vs := []) (t1s := []) (t2s := [word_type]); reflexivity.
Qed.

Lemma copy_trace q entry reads writes q' :
  lookup_N (s_funcs (snd q)) entry = Some (FC_func_native read_type cat_inst copy_code) ->
  serves stdin stdout adapter_read adapter_write good q reads writes q' ->
  exists outcome,
    copy_spec reads writes = Some outcome /\
    (forall caller,
       reduce_trans (fst q, snd q, caller, invocation entry [])
                    (fst q', snd q', caller, [v_to_e (CatContract.i32 (status outcome))])) /\
    stdout (fst q') = stdout (fst q) ++ written outcome /\
    (exists rest, stdin (fst q) = written outcome ++ rest) /\
    match outcome with
    | Copied copied => stdin (fst q) = copied /\ stdin (fst q') = []
    | Failed _ => True
    end.
Proof.
  intros Hentry Hserves.
  destruct (serves_transfer _ _ _ _ Hserves) as [copied [failed Htransfer]].
  exists (copy_outcome failed copied).
  split; [eapply transfer_matches_contract; exact Htransfer |].
  destruct (transfer_streams _ _ _ _ _ _ Htransfer) as [Hout [Hprefix Hsuccess]].
  split.
  - intro caller. pose proof (call_copy q caller entry _ _ _ _ _ Hentry Htransfer) as Hrun.
    destruct failed; exact Hrun.
  - destruct failed; cbn [copy_outcome written].
    + split; [exact Hout | split; [exact Hprefix | exact I]].
    + split; [exact Hout | split; [exact Hprefix | exact (Hsuccess eq_refl)]].
Qed.

Section Progress.
Context (ready : machine -> Prop).
Hypothesis read_ready : forall q, ready q ->
  exists q', ready q' /\ read_event q
    (match stdin (fst q) with [] => EndOfInput | b :: _ => ReadByte b end) q'.
Hypothesis write_ready : forall q b, ready q ->
  exists q', ready q' /\ write_event q b false q'.

Lemma finite_transfer input q :
  ready q -> stdin (fst q) = input ->
  exists reads writes q', transfer q reads writes input false q'.
Proof.
  revert q. induction input as [| b rest IH]; intros q Hready Hinput.
  - destruct (read_ready q Hready) as [q' [_ Hread]].
    rewrite Hinput in Hread. exists [EndOfInput], [], q'. now apply TransferEnd.
  - destruct (read_ready q Hready) as [mid [Hmid Hread]].
    rewrite Hinput in Hread.
    destruct (write_ready mid b Hmid) as [next [Hnext Hwrite]].
    pose proof Hread as [_ [_ [_ Hremaining]]].
    pose proof Hwrite as [_ [_ [Hunchanged _]]].
    assert (Hrest : stdin (fst next) = rest) by congruence.
    destruct (IH next Hnext Hrest) as [reads [writes [q' Htransfer]]].
    exists (ReadByte b :: reads), (true :: writes), q'. eapply TransferByte; eassumption.
Qed.

Lemma copy_finite q entry :
  lookup_N (s_funcs (snd q)) entry = Some (FC_func_native read_type cat_inst copy_code) ->
  ready q ->
  exists q',
    (forall caller,
       reduce_trans (fst q, snd q, caller, invocation entry [])
                    (fst q', snd q', caller, [v_to_e (CatContract.i32 0)])) /\
    stdout (fst q') = stdout (fst q) ++ stdin (fst q) /\ stdin (fst q') = [].
Proof.
  intros Hentry Hready.
  destruct (finite_transfer _ q Hready eq_refl) as [reads [writes [q' Htransfer]]].
  destruct (transfer_streams _ _ _ _ _ _ Htransfer) as [Hout [_ Hsuccess]].
  exists q'. split; [| split; [exact Hout | exact (proj2 (Hsuccess eq_refl))]].
  intro caller. exact (call_copy q caller entry _ _ _ _ _ Hentry Htransfer).
Qed.

End Progress.
End Linked.

Lemma serves_good stdin stdout adapter_read adapter_write good q reads writes q' :
  serves stdin stdout adapter_read adapter_write good q reads writes q' -> good q.
Proof. intro Hserves; destruct Hserves; assumption. Qed.

(* Everything the statement needs about the linked cat instance, from one
   linked state and the copy export. *)
Lemma cat_links (s : store_record) cat_inst root_read root_write entry :
  linked s cat_module cat_inst (cat_imports root_read root_write) ->
  exported cat_module cat_inst "copy" entry ->
  lookup_N (inst_funcs cat_inst) 0%N = Some root_read /\
  lookup_N (inst_funcs cat_inst) 1%N = Some root_write /\
  lookup_N (s_funcs s) entry = Some (FC_func_native read_type cat_inst copy_code).
Proof.
  intros Hlinked Hexport.
  destruct (cat_linked_shape s cat_inst root_read root_write Hlinked)
    as [fail [copy [start [Hfuncs Hcopy]]]].
  pose proof (cat_export_copy cat_inst entry Hexport) as Hentry.
  rewrite Hfuncs in Hentry |- *. injection Hentry as <-.
  split; [reflexivity | split; [reflexivity | exact Hcopy]].
Qed.

Lemma cat_copies_traces : copies_traces root_module cat_module.
Proof.
  intros stdin stdout root_inst cat_inst adapter_read adapter_write root_read root_write entry
    Hread_export Hwrite_export Hcopy_export q reads writes q' Hserves.
  destruct (serves_good _ _ _ _ _ _ _ _ _ Hserves) as [_ Hcat].
  destruct (cat_links _ _ _ _ _ Hcat Hcopy_export) as [Hlink_read [Hlink_write Hentry]].
  eapply copy_trace with (root_inst := root_inst) (adapter_read := adapter_read)
    (adapter_write := adapter_write); eassumption.
Qed.

Lemma cat_copies_stdin : copies_stdin root_module cat_module.
Proof.
  intros stdin stdout ready root_inst cat_inst adapter_read adapter_write root_read root_write
    entry Hread_export Hwrite_export Hcopy_export Hgood Hread_ready Hwrite_ready q Hready.
  destruct (Hgood q Hready) as [_ Hcat].
  destruct (cat_links _ _ _ _ _ Hcat Hcopy_export) as [Hlink_read [Hlink_write Hentry]].
  eapply copy_finite with (root_inst := root_inst) (adapter_read := adapter_read)
    (adapter_write := adapter_write) (ready := ready); try eassumption.
  - intros q0 Hready0. destruct (Hread_ready q0 Hready0) as [q1 [Hready1 Hcall]].
    exists q1. split; [exact Hready1 | split; [apply Hgood; exact Hready0 | exact Hcall]].
  - intros q0 b Hready0. destruct (Hwrite_ready q0 b Hready0) as [q1 [Hready1 Hcall]].
    exists q1. split; [exact Hready1 | split; [apply Hgood; exact Hready0 | exact Hcall]].
Qed.

(* A non-returning call bubbles through the branch, function label and frame. *)
Lemma start_failed q mid q' caller inst start copy fail :
  lookup_N (s_funcs (snd q)) start = Some (FC_func_native start_type inst start_code) ->
  lookup_N (inst_funcs inst) 3%N = Some copy ->
  lookup_N (inst_funcs inst) 2%N = Some fail ->
  reduce_trans (at_code q (Build_frame [] inst) (invocation copy []))
               (at_code mid (Build_frame [] inst) [admin_word I32.one]) ->
  reduce_trans (at_code mid (Build_frame [] inst) (invocation fail []))
               (at_code q' (Build_frame [] inst) [AI_trap]) ->
  reduce_trans (at_code q caller (invocation start [])) (at_code q' caller [AI_trap]).
Proof.
  intros Hstart Hcopy Hfail Hrun Hexit.
  set (f := Build_frame [] inst).
  assert (Hbody : reduce_trans (at_code q f (to_e_list (modfunc_body start_code)))
                               (at_code q' f [AI_trap])).
  {
    cbn [start_code modfunc_body to_e_list].
    eapply rt_trans.
    - exact (prefix_call q mid f 3%N copy [] [] [word I32.one]
        [AI_basic (BI_if empty_block [BI_call 2%N; BI_unreachable] [])] Hcopy Hrun).
    - eapply step_then; [apply r_simple, rs_if_true; discriminate |].
      eapply step_then; [eapply r_block with (vs := []) (t1s := []) (t2s := []); reflexivity |].
      eapply rt_trans with (y := at_code q' f [AI_label 0 [] [AI_trap]]).
      + refine (lift_run (LH_rec [] 0 [] (LH_base [] []) [])
          (fun es => [AI_label 0 [] es]) mid f _ q' f _ _ _).
        * intro es. simpl. now rewrite List.app_nil_r.
        * eapply step_then.
          -- eapply r_label with (lh := LH_base [] [AI_basic BI_unreachable]).
             ++ apply r_call. exact Hfail.
             ++ reflexivity.
             ++ reflexivity.
          -- eapply rt_trans with (y := at_code q' f [AI_trap; AI_basic BI_unreachable]).
             ++ exact (lift_run (LH_base [] [AI_basic BI_unreachable])
                  (fun es => es ++ [AI_basic BI_unreachable]) mid f _ q' f _
                  (fun _ => eq_refl) Hexit).
             ++ apply rt_step, r_simple.
                eapply rs_trap with (lh := LH_base [] [AI_basic BI_unreachable]);
                  [discriminate | reflexivity].
      + apply rt_step, r_simple, rs_label_trap.
  }
  eapply step_then.
  - eapply r_invoke_native with (x := 2%N) (ts := []) (es := modfunc_body start_code)
      (ts1 := []) (ts2 := []) (vs := []) (n := 0) (k := 0); try reflexivity.
    exact Hstart.
  - eapply rt_trans; [exact (lift_into_wrapper 0 caller _ _ Hbody) |].
    apply rt_trans with (y := at_code q' caller [AI_frame 0 f [AI_trap]]).
    + apply rt_step, r_frame, r_simple, rs_label_trap.
    + apply rt_step, r_simple, rs_local_trap.
Qed.

Lemma start_succeeded q q' caller inst start copy :
  lookup_N (s_funcs (snd q)) start = Some (FC_func_native start_type inst start_code) ->
  lookup_N (inst_funcs inst) 3%N = Some copy ->
  reduce_trans (at_code q (Build_frame [] inst) (invocation copy []))
               (at_code q' (Build_frame [] inst) [admin_word I32.zero]) ->
  reduce_trans (at_code q caller (invocation start [])) (at_code q' caller []).
Proof.
  intros Hstart Hcopy Hrun.
  set (f := Build_frame [] inst).
  apply (invoke_native (fst q) (snd q) (fst q') (snd q') caller inst start 2%N
    [] [] [] [] (modfunc_body start_code) [] [] f); try reflexivity; [exact Hstart |].
  eapply rt_trans.
  - exact (prefix_call q q' f 3%N copy [] [] [word I32.zero]
      [AI_basic (BI_if empty_block [BI_call 2%N; BI_unreachable] [])] Hcopy Hrun).
  - eapply step_then; [apply r_simple, rs_if_false; reflexivity |].
    eapply step_then; [eapply r_block with (vs := []) (t1s := []) (t2s := []); reflexivity |].
    apply rt_step, r_simple, rs_label_const. reflexivity.
Qed.

Lemma cat_command_traces : command_traces root_module cat_module.
Proof.
  intros stdin stdout exit_code root_inst cat_inst adapter_read adapter_write
    root_read root_write copy start fail Hread Hwrite Hcopy Hstart
    q reads writes mid Hlinked Hserves Hfail.
  destruct (cat_start_links _ _ _ _ _ _ Hlinked Hstart) as [copy' [Hfail_link [Hcopy_link Hstart_body]]].
  pose proof (cat_export_copy _ _ Hcopy) as Hcopy_index.
  assert (copy' = copy) by congruence. subst copy'.
  destruct (cat_copies_traces _ _ _ _ _ _ _ _ _ Hread Hwrite Hcopy _ _ _ _ Hserves)
    as [outcome [Houtcome [Hrun [Hstdout [Hprefix Hinput]]]]].
  destruct outcome as [bytes | bytes].
  - exists (Copied bytes), mid. repeat split; try assumption.
    + intro caller. apply (start_succeeded q mid caller cat_inst start copy); try assumption.
      exact (Hrun (Build_frame [] cat_inst)).
    + exact (proj1 Hinput).
    + exact (proj2 Hinput).
  - destruct (Hfail bytes Houtcome) as [q' [Hexit [_ [Hstdout' Hcode]]]].
    exists (Failed bytes), q'. repeat split; try assumption.
    + intro caller. apply (start_failed q mid q' caller cat_inst start copy fail); try assumption.
      * exact (Hrun (Build_frame [] cat_inst)).
      * exact (Hexit (Build_frame [] cat_inst)).
    + now rewrite Hstdout'.
Qed.

Lemma ready_serves stdin stdout adapter_read adapter_write good ready :
  (forall q, ready q -> good q) ->
  (forall q, ready q -> exists event next, ready next /\
    read_call stdin stdout adapter_read q event next) ->
  (forall q b, ready q -> exists ok next, ready next /\
    write_call stdin stdout adapter_write q b ok next) ->
  forall input q, ready q -> stdin (fst q) = input ->
    exists reads writes final,
      ready final /\ serves stdin stdout adapter_read adapter_write good q reads writes final.
Proof.
  intros Hgood Hreads Hwrites input.
  induction input as [| byte rest IH]; intros q Hready Hinput;
    destruct (Hreads q Hready) as [event [mid [Hmid Hread]]];
    destruct event as [b | |].
  - destruct Hread as [_ [_ Hin]]. rewrite Hinput in Hin. discriminate.
  - exists [EndOfInput], [], mid. split; [exact Hmid |].
    apply serves_end; auto.
  - exists [ReadError], [], mid. split; [exact Hmid |].
    apply serves_read_error; auto.
  - pose proof Hread as [_ [_ Hin]]. rewrite Hinput in Hin.
    injection Hin as Hbyte Hrest. subst b.
    destruct (Hwrites mid byte Hmid) as [ok [next [Hnext Hwrite]]].
    destruct ok.
    + pose proof Hwrite as [_ [Hremaining _]].
      destruct (IH next Hnext (eq_trans Hremaining (eq_sym Hrest)))
        as [reads [writes [final [Hfinal Hserves]]]].
      exists (NextByte byte :: reads), (true :: writes), final. split; [exact Hfinal |].
      eapply serves_byte; eauto.
    + exists [NextByte byte], [false], next. split; [exact Hnext |].
      eapply serves_write_error; eauto.
  - destruct Hread as [_ [_ [Hin _]]]. rewrite Hinput in Hin. discriminate.
  - exists [ReadError], [], mid. split; [exact Hmid |].
    apply serves_read_error; auto.
Qed.

Lemma lfill_terminal_inv n (hole : lholed n) es :
  lfill hole es = [] \/ lfill hole es = [AI_trap] -> es = [] \/ es = [AI_trap].
Proof.
  destruct hole as [prefix suffix | n prefix arity tail inner suffix];
    destruct prefix as [| v prefix]; simpl; intros H.
  - destruct es as [| e es]; [now left |].
    destruct H as [H | H]; [discriminate |].
    injection H as <- H. apply app_eq_nil in H as [-> _]. now right.
  - destruct v as [num | vec | ref]; try destruct ref; destruct H; discriminate.
  - destruct H; discriminate.
  - destruct v as [num | vec | ref]; try destruct ref; destruct H; discriminate.
Qed.

Lemma lfill_nonempty n (hole : lholed n) es :
  es <> [] -> lfill hole es <> [].
Proof.
  destruct hole as [prefix suffix | n prefix arity tail inner suffix]; destruct prefix;
    destruct es; simpl; congruence.
Qed.

Lemma terminal_instructions hs s f code :
  code = [] \/ code = [AI_trap] -> terminal (hs, s, f, code).
Proof.
  intros Hcode [[[hs' s'] f'] code'] Hstep.
  unfold reduce_tuple in Hstep.
  induction Hstep; try solve [destruct Hcode; discriminate].
  all: try solve [
    rewrite properties.cat_app in Hcode;
    destruct Hcode as [Hnil | Htrap];
    [apply app_eq_nil in Hnil as [_ Hnil]; discriminate
    | apply app_eq_unit in Htrap as [[_ Hlast] | [_ Hlast]]; discriminate]].
  - inversion H; subst; try solve
      [destruct Hcode; discriminate
      | match type of Hcode with
        | context [?prefix ++ _] => destruct prefix; destruct Hcode; discriminate
        end].
    destruct Hcode as [Hnil | Htrap].
    + eapply (lfill_nonempty _ _ [AI_trap]); [discriminate | eassumption].
    + contradiction.
  - apply IHHstep. apply (lfill_terminal_inv _ lh). now rewrite H.
Qed.

Lemma prefix_transitive x y z : prefix x y -> prefix y z -> prefix x z.
Proof. intros [r ->] [t ->]. exists (r ++ t). now rewrite List.app_assoc. Qed.

Lemma stdout_step stdout : host_stdout_append stdout ->
  forall x y, reduce_tuple x y -> prefix (config_stream stdout x) (config_stream stdout y).
Proof.
  intros Happend [[[hs s] f] code] [[[hs' s'] f'] code'] Hstep.
  unfold reduce_tuple in Hstep. cbn [config_stream].
  induction Hstep; try solve [exists []; now rewrite List.app_nil_r].
  all: eauto.
Qed.

Lemma prefix_runs stdout :
  (forall x y, reduce_tuple x y -> prefix (config_stream stdout x) (config_stream stdout y)) ->
  forall x y, reduce_trans x y -> prefix (config_stream stdout x) (config_stream stdout y).
Proof.
  intros Hstep x y Hrun. induction Hrun.
  - now apply Hstep.
  - exists []. now rewrite List.app_nil_r.
  - eapply prefix_transitive; eassumption.
Qed.

Lemma cat_command_total : command_total root_module cat_module.
Proof.
  intros stdin stdout exit_code ready root_inst cat_inst adapter_read adapter_write
    root_read root_write copy start fail Hread Hwrite Hcopy Hstart
    Hcommand Hlinked Hreads Hwrites Hrunning Hexits Happend q caller Hready.
  cbn zeta. intro Hunique.
  destruct (ready_serves stdin stdout adapter_read adapter_write _ ready Hlinked Hreads Hwrites
    (stdin (fst q)) q Hready eq_refl)
    as [reads [writes [mid [Hmid Hserves]]]].
  destruct (cat_command_traces stdin stdout exit_code root_inst cat_inst adapter_read adapter_write
    root_read root_write copy start fail Hread Hwrite Hcopy Hstart
    q reads writes mid (Hcommand q Hready) Hserves (fun _ _ => Hexits mid Hmid))
    as [outcome [final [_ [Hrun [Hstdout [Hprefix Hresult]]]]]].
  exists outcome, final. cbn zeta.
  assert (Hterminal : terminal (fst final, snd final, caller, entry_result outcome)).
  { apply terminal_instructions. destruct outcome; cbn; auto. }
  split; [exact Hterminal |]. split; [exact Hstdout |].
  split; [destruct Hprefix as [rest Hrest]; now exists rest |].
  split.
  - destruct outcome; cbn in *; [| exact Hresult].
    destruct Hresult as [-> [Heq Hempty]].
    split; [symmetry; exact Heq | split; [exact Hempty | now apply Hrunning]].
  - intros current Hcurrent.
    destruct (deterministic_terminal_run reduce_tuple _ _ Hunique (Hrun caller) Hterminal current Hcurrent)
      as [Htail Hacc].
    split; [| now split].
    destruct (prefix_runs stdout (stdout_step stdout Happend) _ _ Hcurrent) as [bytes Hbytes].
    destruct (prefix_runs stdout (stdout_step stdout Happend) _ _ Htail) as [tail Htail_bytes].
    change (stdout (fst final) = config_stream stdout current ++ tail) in Htail_bytes.
    change (config_stream stdout current = stdout (fst q) ++ bytes) in Hbytes.
    rewrite Hstdout, Hbytes, <- List.app_assoc in Htail_bytes.
    apply app_inv_head in Htail_bytes.
    exists bytes. split; [exact Hbytes |].
    apply (prefix_transitive bytes (written outcome) (stdin (fst q))).
    + now exists tail.
    + exact Hprefix.
Qed.

End Execution.

Section Instantiation.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma cat_command_instantiates : command_instantiates root_module cat_module.
Proof.
  intros hs read write count byte fail.
  do 4 eexists. exists 5%N, 6%N, 9%N, 10%N.
  split.
  - eapply interp_instantiate_sound.interp_instantiate_imp_instantiate
      with (hs := hs) (hs' := hs) (str := "").
    vm_compute. reflexivity.
  - split.
    + eapply interp_instantiate_sound.interp_instantiate_imp_instantiate
        with (hs := hs) (hs' := hs) (str := "").
      vm_compute. reflexivity.
    + repeat split.
      * exists [0%N; 1%N; 2%N; 3%N], [5%N; 6%N; 7%N; 8%N].
        split; [reflexivity |]. split.
        -- cbn [root_module mod_imports].
           repeat apply Forall2_cons; try apply Forall2_nil;
             (split; [eexists; reflexivity |
               intros _; split; intro Hname;
               first [reflexivity | vm_compute in Hname; discriminate]]).
        -- repeat (apply Forall2_cons; [eexists; split; reflexivity | ]).
           apply Forall2_nil.
      * exists [5%N; 6%N; 4%N], [9%N; 10%N]. split; [reflexivity |]. split.
        -- { apply Forall2_cons; [| apply Forall2_cons; [| apply Forall2_cons; [| apply Forall2_nil]]].
           all: split; [eexists; reflexivity |].
           all: split.
           all: unfold cat_imports.
           all: first
             [ intros Hm; split; intro Hn;
               first [reflexivity | vm_compute in Hm; discriminate | vm_compute in Hn; discriminate]
             | intros Hm Hn;
               first [reflexivity | vm_compute in Hm; discriminate | vm_compute in Hn; discriminate] ]. }
        -- repeat (apply Forall2_cons; [eexists; split; reflexivity | ]).
           apply Forall2_nil.
      * exists 4%N. split; [left; reflexivity | reflexivity].
      * exists 5%N. split; [right; left; reflexivity | reflexivity].
      * exists 3%N. split; [left; reflexivity | reflexivity].
      * exists 4%N. split; [right; left; reflexivity | reflexivity].
Qed.
End Instantiation.

Lemma response_preserves input prev next :
  response prev next -> dialogue_valid input prev -> dialogue_valid input next.
Proof.
  intros Hstep. destruct Hstep; cbn; intros Hvalid; try exact Hvalid.
  - now rewrite List.app_nil_r in Hvalid.
  - now exists input0.
  - now rewrite <- List.app_assoc.
  - now exists (b :: rest).
Qed.

Definition responses_left (state : dialogue) : nat :=
  match state with
  | AwaitRead input _ => 2 * List.length input + 1
  | AwaitWrite _ input _ => 2 * List.length input + 2
  | Done _ => 0
  end.

Lemma response_descends prev next :
  response prev next -> responses_left next < responses_left prev.
Proof. intro Hstep. destruct Hstep; simpl; lia. Qed.

Lemma cat_all_responses : all_responses.
Proof.
  intros input state Hrun.
  assert (forall start finish, clos_refl_trans _ response start finish ->
    dialogue_valid input start -> dialogue_valid input finish) as Hvalid.
  { intros start finish Hpath. induction Hpath; eauto using response_preserves. }
  split; [exact (Hvalid _ _ Hrun eq_refl) |].
  split.
  - refine (well_founded_lt_compat _ responses_left _ _ state).
    intros cur next Hstep. exact (response_descends next cur Hstep).
  - destruct state as [rest out | b rest out | outcome]; intros Hterminal.
    + exfalso. exact (Hterminal _ (response_read_error rest out)).
    + exfalso. exact (Hterminal _ (response_write_error b rest out)).
    + now exists outcome.
Qed.

Section DialogueTrace.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma cat_trace_dialogues stdin stdout read write :
  @trace_dialogues hfc memory runtime stdin stdout read write.
Proof.
  intros good q reads writes final initial outcome Hserve.
  revert initial outcome.
  induction Hserve as [q q' reads writes Hgood Hread
     | q q' reads writes Hgood Hread
     | q mid q' b reads writes Hgood Hread Hmid Hwrite
     | q mid next final b reads writes Hgood Hread Hmid Hwrite Hrest IH];
    intros initial outcome Hspec.
  - inversion Hspec; subst outcome.
    destruct Hread as [_ [_ [Hempty _]]].
    rewrite Hempty. cbn [append_outcome]. rewrite List.app_nil_r.
    apply rt_step, response_eof.
  - inversion Hspec; subst outcome.
    cbn [append_outcome]. rewrite List.app_nil_r.
    apply rt_step, response_read_error.
  - inversion Hspec; subst outcome.
    destruct Hread as [_ [_ Hin]]. rewrite Hin.
    cbn [append_outcome]. rewrite List.app_nil_r.
    eapply rt_trans; [apply rt_step, response_byte | apply rt_step, response_write_error].
  - cbn [copy_spec] in Hspec.
    destruct (copy_spec reads writes) as [tail |] eqn:Htail; [| discriminate].
    inversion Hspec; subst outcome.
    destruct Hread as [_ [_ Hin]].
    destruct Hwrite as [_ [Hremain Hout]].
    rewrite Hin.
    eapply rt_trans; [apply rt_step, response_byte |].
    eapply rt_trans; [apply rt_step, response_write |].
    rewrite <- Hremain.
    specialize (IH (initial ++ [b]) tail eq_refl).
    destruct tail; cbn [append_outcome prepend] in *;
      rewrite <- List.app_assoc in IH; exact IH.
Qed.

End DialogueTrace.

Lemma copy_accepted : CatContract.accepted artifact_bytes cat_bytes.
Proof.
  exists root_module, cat_module.
  split; [exact root_decodes |]. split; [exact cat_decodes |].
  intros hfc memory runtime.
  split; [apply cat_is_linkable |].
  split; [apply cat_copies_traces | apply cat_copies_stdin].
Qed.

Theorem artifact_accepted :
  CatContract.command_accepted artifact_bytes cat_bytes adapter_bytes.
Proof.
  split; [exact copy_accepted |]. split; [exact cat_all_responses |].
  exists root_module, cat_module.
  refine (ex_intro _ _ _).
  split; [exact root_decodes |]. split; [exact cat_decodes |].
  split; [vm_compute; reflexivity |].
  intros hfc memory runtime. split; [intros; apply cat_trace_dialogues |].
  split; [apply cat_command_instantiates |].
  split; [apply cat_command_traces | apply cat_command_total].
Qed.

Print Assumptions artifact_accepted.
