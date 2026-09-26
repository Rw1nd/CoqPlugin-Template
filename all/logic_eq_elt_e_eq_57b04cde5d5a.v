(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: RegSet_eq_leibniz_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_57b04cde5d5a.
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
Lemma RegSet_eq_leibniz_user:
  forall x y : RegSet.elt,
    RegSet.E.eq x y -> x = y.
Proof.
  intros x y H.
  exact H.
Qed.

End CoqLoad_57b04cde5d5a.
