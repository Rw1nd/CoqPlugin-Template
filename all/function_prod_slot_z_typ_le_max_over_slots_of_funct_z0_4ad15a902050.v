(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: max_over_slots_of_funct_nonneg_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4ad15a902050.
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

Lemma max_over_list_nonneg_user:
  forall A (valu : A -> Z) l,
    0 <= max_over_list valu l.
Proof.
  intros A valu l.
  unfold max_over_list.
  apply fold_left_max_acc_user.
Qed.

Lemma max_over_instrs_nonneg_user:
  forall f valu,
    0 <= max_over_instrs f valu.
Proof.
  intros f valu.
  unfold max_over_instrs.
  apply max_over_list_nonneg_user.
Qed.


(* Extracted target lemma. *)
Lemma max_over_slots_of_funct_nonneg_user:
  forall f valu,
    0 <= max_over_slots_of_funct f valu.
Proof.
  intros f valu.
  unfold max_over_slots_of_funct.
  apply max_over_instrs_nonneg_user.
Qed.

End CoqLoad_4ad15a902050.
