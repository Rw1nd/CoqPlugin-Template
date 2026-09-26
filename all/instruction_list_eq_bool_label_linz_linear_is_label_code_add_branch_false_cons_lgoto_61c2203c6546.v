(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_add_branch_nonlabel
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_61c2203c6546.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Maps Ordered Errors Lattice Kildall.

From compcert Require Import AST Op Locations LTL Linear.

From compcert Require Import Linearize.

From Coq Require Import List String.

Import Linearize.

Import ListNotations.

Definition linz_linear_is_label (i : Linear.instruction) : bool :=
  match i with
  | Linear.Llabel _ => true
  | _ => false
  end.

Lemma linz_starts_with_nonlabel :
  forall lbl i k,
    linz_linear_is_label i = false ->
    starts_with lbl (i :: k) = false.
Proof.
  intros lbl i k H.
  destruct i; simpl in *; try discriminate; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma linz_add_branch_nonlabel :
  forall s i k,
    linz_linear_is_label i = false ->
    add_branch s (i :: k) = Linear.Lgoto s :: i :: k.
Proof.
  intros s i k H.
  unfold add_branch.
  rewrite linz_starts_with_nonlabel by exact H.
  reflexivity.
Qed.

End CoqLoad_61c2203c6546.
