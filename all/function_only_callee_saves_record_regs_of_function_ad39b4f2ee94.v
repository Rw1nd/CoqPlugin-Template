(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: record_regs_of_function_only_callee_saves_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad39b4f2ee94.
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

Lemma only_callee_saves_empty_user:
  only_callee_saves RegSet.empty.
Proof.
  unfold only_callee_saves.
  intros r HIn.
  exfalso.
  exact (RegSet.empty_1 HIn).
Qed.

Lemma RegSet_eq_leibniz_user:
  forall x y : RegSet.elt,
    RegSet.E.eq x y -> x = y.
Proof.
  intros x y H.
  exact H.
Qed.

Lemma record_reg_only_callee_saves_user:
  forall u r,
    only_callee_saves u ->
    only_callee_saves (record_reg u r).
Proof.
  intros u r Hu.
  unfold only_callee_saves in *.
  intros r0 HIn.
  unfold record_reg in HIn.
  destruct (is_callee_save r) eqn:Hsave.
  - destruct (RegSet.E.eq_dec r r0) as [Heq | Hneq].
    + pose proof (RegSet_eq_leibniz_user _ _ Heq) as Heq'.
      subst r0.
      exact Hsave.
    + apply Hu.
      eapply RegSet.add_3; eauto.
  - apply Hu.
    exact HIn.
Qed.

Lemma record_regs_only_callee_saves_user:
  forall u rl,
    only_callee_saves u ->
    only_callee_saves (record_regs u rl).
Proof.
  intros u rl Hu.
  revert u Hu.
  induction rl as [| a rl IH]; simpl; intros u Hu.
  - exact Hu.
  - apply IH.
    apply record_reg_only_callee_saves_user.
    exact Hu.
Qed.

Lemma record_regs_of_instr_only_callee_saves_user:
  forall u i,
    only_callee_saves u ->
    only_callee_saves (record_regs_of_instr u i).
Proof.
  intros u i Hu.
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
  - apply record_reg_only_callee_saves_user; exact Hu.
  - apply record_reg_only_callee_saves_user; exact Hu.
  - apply record_reg_only_callee_saves_user; exact Hu.
  - apply record_reg_only_callee_saves_user; exact Hu.
  - apply record_regs_only_callee_saves_user.
    apply record_regs_only_callee_saves_user.
    exact Hu.
Qed.

Lemma fold_left_record_regs_of_instr_only_callee_saves_user:
  forall code u,
    only_callee_saves u ->
    only_callee_saves (fold_left record_regs_of_instr code u).
Proof.
  intros code.
  induction code as [| i code IH]; simpl; intros u Hu.
  - exact Hu.
  - apply IH.
    apply record_regs_of_instr_only_callee_saves_user.
    exact Hu.
Qed.


(* Extracted target lemma. *)
Lemma record_regs_of_function_only_callee_saves_user:
  forall f,
    only_callee_saves (record_regs_of_function f).
Proof.
  intros f.
  unfold record_regs_of_function.
  apply fold_left_record_regs_of_instr_only_callee_saves_user.
  apply only_callee_saves_empty_user.
Qed.

End CoqLoad_ad39b4f2ee94.
