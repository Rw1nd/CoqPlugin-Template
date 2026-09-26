(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: setpair_one_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b779633d7af6.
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

Lemma loc_diff_irrefl :
  forall l, ~ Loc.diff l l.
Proof.
  intros l.
  apply Loc.same_not_diff.
Qed.

Lemma locmap_get_set_diff :
  forall l1 l2 v m,
    Loc.diff l1 l2 ->
    Locmap.get l2 (Locmap.set l1 v m) = Locmap.get l2 m.
Proof.
  intros l1 l2 v m Hdiff.
  unfold Locmap.get, Locmap.set.
  destruct (Loc.eq l1 l2) as [E | NE].
  - subst l2. exfalso. apply (loc_diff_irrefl l1). exact Hdiff.
  - destruct (Loc.diff_dec l1 l2) as [D | ND].
    + reflexivity.
    + contradiction.
Qed.


(* Extracted target lemma. *)
Lemma setpair_one_other :
  forall r l v m,
    Loc.diff (R r) l ->
    Locmap.get l (setpair (One r) v m) = Locmap.get l m.
Proof.
  intros.
  unfold setpair.
  apply locmap_get_set_diff.
  exact H.
Qed.

End CoqLoad_b779633d7af6.
