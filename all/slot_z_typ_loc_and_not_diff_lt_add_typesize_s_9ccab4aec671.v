(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_stack_not_diff_overlap
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9ccab4aec671.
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
Lemma loc_stack_not_diff_overlap :
  forall sl d1 t1 d2 t2,
    ~ Loc.diff (S sl d1 t1) (S sl d2 t2) ->
    d1 < d2 + typesize t2 /\ d2 < d1 + typesize t1.
Proof.
  intros sl d1 t1 d2 t2 H.
  assert (H1: ~ (d1 + typesize t1 <= d2)).
  { intro C. apply H. simpl. right. left. exact C. }
  assert (H2: ~ (d2 + typesize t2 <= d1)).
  { intro C. apply H. simpl. right. right. exact C. }
  split; lia.
Qed.

End CoqLoad_9ccab4aec671.
