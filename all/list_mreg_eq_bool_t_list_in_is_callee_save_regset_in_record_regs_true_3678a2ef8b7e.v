(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: record_regs_in_list_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3678a2ef8b7e.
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


(* Extracted target lemma. *)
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

End CoqLoad_3678a2ef8b7e.
