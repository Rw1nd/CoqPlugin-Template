(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: fold_left_record_regs_of_instr_preserves_in_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_77635229f66a.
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


(* Extracted target lemma. *)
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

End CoqLoad_77635229f66a.
