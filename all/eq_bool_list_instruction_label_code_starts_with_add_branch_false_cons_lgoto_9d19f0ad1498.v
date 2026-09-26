(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_add_branch_when_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9d19f0ad1498.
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


(* Extracted target lemma. *)
Lemma linz_add_branch_when_false :
  forall s k,
    starts_with s k = false ->
    add_branch s k = Linear.Lgoto s :: k.
Proof.
  intros s k H.
  unfold add_branch.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_9d19f0ad1498.
