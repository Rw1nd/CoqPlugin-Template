(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: record_regs_of_instr_records_defined_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7be79757149c.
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


(* Extracted target lemma. *)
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

End CoqLoad_7be79757149c.
