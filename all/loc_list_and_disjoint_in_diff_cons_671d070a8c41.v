(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_disjoint_cons_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_671d070a8c41.
From Coq Require Import OrderedType.

From compcert Require Import Coqlib Maps Ordered AST Values.

From compcert Require Export Machregs.

From compcert Require Import Locations.

Require Import List ZArith Lia.

Definition getpair := Locmap.getpair.

Definition setpair := Locmap.setpair.

Definition setres := Locmap.setres.

Import ListNotations.

Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma loc_disjoint_cons_left :
  forall x l1 l2,
    Loc.disjoint (x :: l1) l2 ->
    (forall y, In y l2 -> Loc.diff x y) /\ Loc.disjoint l1 l2.
Proof.
  intros x l1 l2 H.
  split.
  - intros y Hy. apply H; simpl; auto.
  - intros r s Hr Hs. apply H; simpl; auto.
Qed.

End CoqLoad_671d070a8c41.
