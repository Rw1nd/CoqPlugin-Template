(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: In_RegSet_eq_InA_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2382e2adec10.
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


(* Extracted target lemma. *)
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

End CoqLoad_2382e2adec10.
