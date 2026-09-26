(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: function_bounds_within_bounds_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b23d4c4da873.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Ordered.

From compcert Require Import Intv.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Machregs Locations.

From compcert Require Import Linear.

From compcert Require Import Conventions.

From compcert.backend Require Import Bounds.

Require Import Coq.Lists.List.

From Stdlib.Sorting Require Import SetoidList.

Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Local Open Scope list_scope.

Lemma fold_left_app_user:
  forall A B (f : A -> B -> A) l1 l2 acc,
    fold_left f (l1 ++ l2) acc =
    fold_left f l2 (fold_left f l1 acc).
Proof.
  intros A B f l1.
  induction l1 as [| x l1 IH]; intros l2 acc; simpl.
  - reflexivity.
  - apply IH.
Qed.

Lemma slots_of_locs_complete_user:
  forall l sl ofs ty,
    In (S sl ofs ty) l ->
    In (sl, ofs, ty) (slots_of_locs l).
Proof.
  induction l as [| a l IH]; simpl; intros sl ofs ty H.
  - contradiction.
  - destruct a as [r | sl0 ofs0 ty0].
    + apply IH.
      destruct H as [Heq | Hin].
      * inversion Heq.
      * exact Hin.
    + destruct H as [H | H].
      * inversion H; subst.
        simpl.
        left; reflexivity.
      * simpl.
        right.
        apply IH; exact H.
Qed.

Lemma slots_of_instr_builtin_arg_complete_user:
  forall ef args res sl ofs ty,
    In (S sl ofs ty) (params_of_builtin_args args) ->
    In (sl, ofs, ty) (slots_of_instr (Lbuiltin ef args res)).
Proof.
  intros ef args res sl ofs ty H.
  simpl.
  apply slots_of_locs_complete_user.
  exact H.
Qed.

Lemma fold_left_max_acc_user:
  forall A (valu : A -> Z) l acc,
    acc <= fold_left (fun m x => Z.max m (valu x)) l acc.
Proof.
  intros A valu l.
  induction l as [| x l IH]; simpl; intros acc.
  - apply Z.le_refl.
  - eapply Z.le_trans.
    + apply Z.le_max_l.
    + apply IH.
Qed.

Lemma fold_left_max_member_user:
  forall A (valu : A -> Z) l acc x,
    In x l ->
    valu x <= fold_left (fun m y => Z.max m (valu y)) l acc.
Proof.
  intros A valu l.
  induction l as [| a l IH]; simpl; intros acc x HIn.
  - contradiction.
  - destruct HIn as [HIn | HIn].
    + subst a.
      eapply Z.le_trans.
      * apply Z.le_max_r.
      * apply fold_left_max_acc_user.
    + apply IH.
      exact HIn.
Qed.

Lemma max_over_list_in_user:
  forall A (valu : A -> Z) l x,
    In x l ->
    valu x <= max_over_list valu l.
Proof.
  intros A valu l x HIn.
  unfold max_over_list.
  apply fold_left_max_member_user.
  exact HIn.
Qed.

Lemma max_over_slots_of_instr_in_user:
  forall valu i s,
    In s (slots_of_instr i) ->
    valu s <= max_over_slots_of_instr valu i.
Proof.
  intros valu i s HIn.
  unfold max_over_slots_of_instr.
  apply max_over_list_in_user.
  exact HIn.
Qed.

Lemma max_over_instrs_in_user:
  forall f valu i,
    In i f.(fn_code) ->
    valu i <= max_over_instrs f valu.
Proof.
  intros f valu i HIn.
  unfold max_over_instrs.
  apply max_over_list_in_user.
  exact HIn.
Qed.

Lemma max_over_slots_of_funct_in_user:
  forall f valu i s,
    In i f.(fn_code) ->
    In s (slots_of_instr i) ->
    valu s <= max_over_slots_of_funct f valu.
Proof.
  intros f valu i s HInI HInS.
  unfold max_over_slots_of_funct.
  eapply Z.le_trans.
  - apply max_over_slots_of_instr_in_user.
    exact HInS.
  - apply max_over_instrs_in_user.
    exact HInI.
Qed.

Lemma record_reg_in_self_user:
  forall u r,
    is_callee_save r = true ->
    RegSet.In r (record_reg u r).
Proof.
  intros u r H.
  unfold record_reg.
  rewrite H.
  apply RegSet.add_1.
  reflexivity.
Qed.

Lemma record_reg_preserves_in_user:
  forall u r x,
    RegSet.In x u ->
    RegSet.In x (record_reg u r).
Proof.
  intros u r x HIn.
  unfold record_reg.
  destruct (is_callee_save r); auto.
  apply RegSet.add_2.
  exact HIn.
Qed.

Lemma record_regs_preserves_in_user:
  forall u rl r,
    RegSet.In r u ->
    RegSet.In r (record_regs u rl).
Proof.
  intros u rl r HIn.
  revert u r HIn.
  induction rl as [| a rl IH]; simpl; intros u r HIn.
  - exact HIn.
  - apply IH.
    apply record_reg_preserves_in_user.
    exact HIn.
Qed.

Lemma RegSet_eq_leibniz_user:
  forall x y : RegSet.elt,
    RegSet.E.eq x y -> x = y.
Proof.
  intros x y H.
  exact H.
Qed.

Lemma record_regs_in_list_user:
  forall u rl r,
    In r rl ->
    is_callee_save r = true ->
    RegSet.In r (record_regs u rl).
Proof.
  intros u rl r HIn Hsave.
  revert u.
  induction rl as [| a rl IH]; simpl; intros u.
  - contradiction.
  - destruct HIn as [HIn | HIn].
    + subst a.
      apply record_regs_preserves_in_user.
      apply record_reg_in_self_user.
      exact Hsave.
    + apply IH.
      exact HIn.
Qed.

Lemma record_regs_of_instr_preserves_in_user:
  forall u i r,
    RegSet.In r u ->
    RegSet.In r (record_regs_of_instr u i).
Proof.
  intros u i r HIn.
  destruct i as
      [sl ofs ty dst
      | src sl ofs ty
      | op args res
      | chunk addr args dst
      | chunk addr args src
      | sg ros
      | sg ros
      | ef args res
      | lbl
      | lbl
      | cond args lbl
      | arg tbl
      | ]; simpl; auto.
  - apply record_reg_preserves_in_user; exact HIn.
  - apply record_reg_preserves_in_user; exact HIn.
  - apply record_reg_preserves_in_user; exact HIn.
  - apply record_reg_preserves_in_user; exact HIn.
  - apply record_regs_preserves_in_user.
    apply record_regs_preserves_in_user.
    exact HIn.
Qed.

Lemma record_regs_of_instr_records_defined_user:
  forall u i r,
    defined_by_instr r i ->
    is_callee_save r = true ->
    RegSet.In r (record_regs_of_instr u i).
Proof.
  intros u i r Hdef Hsave.
  destruct i as
      [sl ofs ty dst
      | src sl ofs ty
      | op args res
      | chunk addr args dst
      | chunk addr args src
      | sg ros
      | sg ros
      | ef args res
      | lbl
      | lbl
      | cond args lbl
      | arg tbl
      | ]; simpl in Hdef; try contradiction.
  - subst.
    apply record_reg_in_self_user.
    exact Hsave.
  - subst.
    apply record_reg_in_self_user.
    exact Hsave.
  - subst.
    apply record_reg_in_self_user.
    exact Hsave.
  - destruct Hdef as [HIn | HIn].
    + apply record_regs_preserves_in_user.
      apply record_regs_in_list_user with (u := u).
      * exact HIn.
      * exact Hsave.
    + apply record_regs_in_list_user with
        (u := record_regs u (params_of_builtin_res res)).
      * exact HIn.
      * exact Hsave.
Qed.

Lemma fold_left_record_regs_of_instr_preserves_in_user:
  forall code u r,
    RegSet.In r u ->
    RegSet.In r (fold_left record_regs_of_instr code u).
Proof.
  intros code.
  induction code as [| i code IH]; simpl; intros u r HIn.
  - exact HIn.
  - apply IH.
    apply record_regs_of_instr_preserves_in_user.
    exact HIn.
Qed.

Lemma record_regs_of_function_records_defined_user:
  forall f i r,
    In i f.(fn_code) ->
    defined_by_instr r i ->
    is_callee_save r = true ->
    RegSet.In r (record_regs_of_function f).
Proof.
  intros f i r HInI Hdef Hsave.
  unfold record_regs_of_function.
  destruct (in_split i f.(fn_code) HInI) as [c1 [c2 Hcode]].
  rewrite Hcode.
  rewrite fold_left_app_user.
  simpl.
  apply fold_left_record_regs_of_instr_preserves_in_user.
  apply record_regs_of_instr_records_defined_user; auto.
Qed.

Lemma InA_RegSet_eq_In_user:
  forall x l,
    SetoidList.InA RegSet.E.eq x l ->
    In x l.
Proof.
  intros x l H.
  induction H; simpl.
  - left.
    apply RegSet_eq_leibniz_user.
    symmetry in H; exact H.
  - right.
    exact IHInA.
Qed.

Lemma RegSet_In_elements_user:
  forall s r,
    RegSet.In r s ->
    In r (RegSet.elements s).
Proof.
  intros s r HIn.
  apply InA_RegSet_eq_In_user.
  apply RegSet.elements_1.
  exact HIn.
Qed.

Lemma function_bounds_used_callee_save_eq_user:
  forall f,
    used_callee_save (function_bounds f) =
    RegSet.elements (record_regs_of_function f).
Proof.
  intros f.
  unfold function_bounds.
  simpl.
  reflexivity.
Qed.

Lemma function_bounds_bound_local_eq_user:
  forall f,
    bound_local (function_bounds f) =
    max_over_slots_of_funct f local_slot.
Proof.
  intros f.
  unfold function_bounds.
  simpl.
  reflexivity.
Qed.

Lemma function_bounds_bound_outgoing_eq_user:
  forall f,
    bound_outgoing (function_bounds f) =
    Z.max (max_over_instrs f outgoing_space)
          (max_over_slots_of_funct f outgoing_slot).
Proof.
  intros f.
  unfold function_bounds.
  simpl.
  reflexivity.
Qed.

Lemma function_bounds_local_slot_bound_user:
  forall f i ofs ty,
    In i f.(fn_code) ->
    In (Local, ofs, ty) (slots_of_instr i) ->
    ofs + typesize ty <= bound_local (function_bounds f).
Proof.
  intros f i ofs ty HInI HInS.
  rewrite function_bounds_bound_local_eq_user.
  change (local_slot (Local, ofs, ty) <= max_over_slots_of_funct f local_slot).
  apply max_over_slots_of_funct_in_user with (i := i); auto.
Qed.

Lemma function_bounds_outgoing_slot_bound_user:
  forall f i ofs ty,
    In i f.(fn_code) ->
    In (Outgoing, ofs, ty) (slots_of_instr i) ->
    ofs + typesize ty <= bound_outgoing (function_bounds f).
Proof.
  intros f i ofs ty HInI HInS.
  rewrite function_bounds_bound_outgoing_eq_user.
  change
    (outgoing_slot (Outgoing, ofs, ty) <=
     Z.max (max_over_instrs f outgoing_space)
           (max_over_slots_of_funct f outgoing_slot)).
  eapply Z.le_trans.
  - apply max_over_slots_of_funct_in_user with
          (valu := outgoing_slot) (i := i) (s := (Outgoing, ofs, ty));
      [exact HInI | exact HInS].
  - apply Z.le_max_r.
Qed.

Lemma function_bounds_slot_bound_user:
  forall f i sl ofs ty,
    In i f.(fn_code) ->
    In (sl, ofs, ty) (slots_of_instr i) ->
    slot_within_bounds (function_bounds f) sl ofs ty.
Proof.
  intros f i sl ofs ty HInI HInS.
  destruct sl; simpl.
  - eapply function_bounds_local_slot_bound_user; eauto.
  - exact I.
  - eapply function_bounds_outgoing_slot_bound_user; eauto.
Qed.

Lemma function_bounds_call_bound_user:
  forall f sg ros,
    In (Lcall sg ros) f.(fn_code) ->
    size_arguments sg <= bound_outgoing (function_bounds f).
Proof.
  intros f sg ros HIn.
  rewrite function_bounds_bound_outgoing_eq_user.
  eapply Z.le_trans.
  - apply max_over_instrs_in_user with (i := Lcall sg ros) (valu := outgoing_space).
    exact HIn.
  - apply Z.le_max_l.
Qed.

Lemma function_bounds_builtin_arg_bound_user:
  forall f ef args res sl ofs ty,
    In (Lbuiltin ef args res) f.(fn_code) ->
    In (S sl ofs ty) (params_of_builtin_args args) ->
    slot_within_bounds (function_bounds f) sl ofs ty.
Proof.
  intros f ef args res sl ofs ty HInI HInA.
  eapply function_bounds_slot_bound_user with (i := Lbuiltin ef args res).
  - exact HInI.
  - apply slots_of_instr_builtin_arg_complete_user.
    exact HInA.
Qed.

Lemma function_bounds_mreg_within_bounds_defined_user:
  forall f i r,
    In i f.(fn_code) ->
    defined_by_instr r i ->
    mreg_within_bounds (function_bounds f) r.
Proof.
  intros f i r HInI Hdef.
  unfold mreg_within_bounds.
  intros Hsave.
  rewrite function_bounds_used_callee_save_eq_user.
  apply RegSet_In_elements_user.
  eapply record_regs_of_function_records_defined_user; eauto.
Qed.

Lemma function_bounds_builtin_reg_bound_user:
  forall f ef args res r,
    In (Lbuiltin ef args res) f.(fn_code) ->
    (In r (params_of_builtin_res res) \/ In r (destroyed_by_builtin ef)) ->
    mreg_within_bounds (function_bounds f) r.
Proof.
  intros f ef args res r HInI HInR.
  eapply function_bounds_mreg_within_bounds_defined_user with
      (i := Lbuiltin ef args res); eauto.
Qed.

Lemma function_bounds_instr_within_bounds_user:
  forall f instr,
    In instr f.(fn_code) ->
    instr_within_bounds (function_bounds f) instr.
Proof.
  intros f instr HIn.
  destruct instr as
      [sl ofs ty dst
      | src sl ofs ty
      | op args res
      | chunk addr args dst
      | chunk addr args src
      | sg ros
      | sg ros
      | ef args res
      | lbl
      | lbl
      | cond args lbl
      | arg tbl
      | ]; simpl.
  - split.
    + eapply function_bounds_slot_bound_user with (i := Lgetstack sl ofs ty dst).
      * exact HIn.
      * simpl. left. reflexivity.
    + eapply function_bounds_mreg_within_bounds_defined_user with
        (i := Lgetstack sl ofs ty dst).
      * exact HIn.
      * simpl. reflexivity.
  - eapply function_bounds_slot_bound_user with (i := Lsetstack src sl ofs ty).
    + exact HIn.
    + simpl. left. reflexivity.
  - eapply function_bounds_mreg_within_bounds_defined_user with
      (i := Lop op args res).
    + exact HIn.
    + simpl. reflexivity.
  - eapply function_bounds_mreg_within_bounds_defined_user with
      (i := Lload chunk addr args dst).
    + exact HIn.
    + simpl. reflexivity.
  - exact I.
  - eapply function_bounds_call_bound_user.
    exact HIn.
  - exact I.
  - split.
    + intros r Hr.
      eapply function_bounds_builtin_reg_bound_user with
          (ef := ef) (args := args) (res := res); eauto.
    + intros sl ofs ty HArg.
      eapply function_bounds_builtin_arg_bound_user with
          (ef := ef) (args := args) (res := res); eauto.
  - exact I.
  - exact I.
  - exact I.
  - exact I.
  - exact I.
Qed.


(* Extracted target lemma. *)
Theorem function_bounds_within_bounds_user:
  forall f,
    function_within_bounds f (function_bounds f).
Proof.
  intros f instr HIn.
  apply function_bounds_instr_within_bounds_user.
  exact HIn.
Qed.

End CoqLoad_b23d4c4da873.
