(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: RegSet_elements_In_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e6e4d28f949d.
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

Lemma In_RegSet_eq_InA_user:
  forall x l,
    In x l ->
    SetoidList.InA RegSet.E.eq x l.
Proof.
  intros x l.
  induction l as [| a l IH]; simpl; intros H.
  - contradiction.
  - destruct H as [H | H].
    + subst a.
      constructor.
      reflexivity.
    + constructor 2.
      apply IH.
      exact H.
Qed.


(* Extracted target lemma. *)
Lemma RegSet_elements_In_user:
  forall s r,
    In r (RegSet.elements s) ->
    RegSet.In r s.
Proof.
  intros s r HIn.
  apply RegSet.elements_2.
  apply In_RegSet_eq_InA_user.
  exact HIn.
Qed.

End CoqLoad_e6e4d28f949d.
