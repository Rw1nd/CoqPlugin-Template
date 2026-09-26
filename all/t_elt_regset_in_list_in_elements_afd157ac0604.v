(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: RegSet_In_elements_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_afd157ac0604.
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

Lemma RegSet_eq_leibniz_user:
  forall x y : RegSet.elt,
    RegSet.E.eq x y -> x = y.
Proof.
  intros x y H.
  exact H.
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


(* Extracted target lemma. *)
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

End CoqLoad_afd157ac0604.
