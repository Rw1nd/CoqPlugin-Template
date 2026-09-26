(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_disjoint_cons_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_58e6ea0d8940.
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
Lemma loc_disjoint_cons_right :
  forall x l1 l2,
    Loc.disjoint l1 (x :: l2) ->
    (forall y, In y l1 -> Loc.diff y x) /\ Loc.disjoint l1 l2.
Proof.
  intros x l1 l2 H.
  split.
  - intros y Hy. apply H; auto. simpl; auto.
  - intros r s Hr Hs. apply H; auto. simpl; auto.
Qed.

End CoqLoad_58e6ea0d8940.
