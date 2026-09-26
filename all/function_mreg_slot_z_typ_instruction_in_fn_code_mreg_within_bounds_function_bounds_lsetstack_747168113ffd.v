(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: function_bounds_mreg_within_bounds_setstack_source_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_747168113ffd.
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

Lemma record_regs_of_function_records_setstack_source_user:
  forall f r sl ofs ty,
    In (Lsetstack r sl ofs ty) f.(fn_code) ->
    is_callee_save r = true ->
    RegSet.In r (record_regs_of_function f).
Proof.
  intros f r sl ofs ty HIn Hsave.
  unfold record_regs_of_function.
  destruct (in_split (Lsetstack r sl ofs ty) f.(fn_code) HIn)
    as [c1 [c2 Hcode]].
  rewrite Hcode.
  rewrite fold_left_app_user.
  simpl.
  apply fold_left_record_regs_of_instr_preserves_in_user.
  simpl.
  apply record_reg_in_self_user.
  exact Hsave.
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


(* Extracted target lemma. *)
Lemma function_bounds_mreg_within_bounds_setstack_source_user:
  forall f r sl ofs ty,
    In (Lsetstack r sl ofs ty) f.(fn_code) ->
    mreg_within_bounds (function_bounds f) r.
Proof.
  intros f r sl ofs ty HIn.
  unfold mreg_within_bounds.
  intros Hsave.
  rewrite function_bounds_used_callee_save_eq_user.
  apply RegSet_In_elements_user.
  eapply record_regs_of_function_records_setstack_source_user; eauto.
Qed.

End CoqLoad_747168113ffd.
