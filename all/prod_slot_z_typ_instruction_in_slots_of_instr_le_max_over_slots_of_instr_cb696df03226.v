(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: max_over_slots_of_instr_in_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cb696df03226.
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


(* Extracted target lemma. *)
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

End CoqLoad_cb696df03226.
