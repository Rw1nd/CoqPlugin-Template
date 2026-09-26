(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_disjoint_app_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_22f292685d69.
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
Lemma loc_disjoint_app_right :
  forall l1 l2 l3,
    Loc.disjoint l1 (l2 ++ l3) <-> Loc.disjoint l1 l2 /\ Loc.disjoint l1 l3.
Proof.
  intros l1 l2 l3.
  split; intros H.
  - split.
    + intros x y Hx Hy.
      apply H; [exact Hx | apply in_or_app; left; exact Hy].
    + intros x y Hx Hy.
      apply H; [exact Hx | apply in_or_app; right; exact Hy].
  - destruct H as [H1 H2].
    intros x y Hx Hy.
    apply in_app_iff in Hy.
    destruct Hy as [Hy | Hy].
    + apply H1; assumption.
    + apply H2; assumption.
Qed.

End CoqLoad_22f292685d69.
