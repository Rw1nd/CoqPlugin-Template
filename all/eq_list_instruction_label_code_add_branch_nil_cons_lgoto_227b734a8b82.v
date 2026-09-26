(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_add_branch_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_227b734a8b82.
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
Lemma linz_add_branch_nil :
  forall s,
    add_branch s nil = [Linear.Lgoto s].
Proof.
  intros s.
  unfold add_branch.
  simpl.
  reflexivity.
Qed.

End CoqLoad_227b734a8b82.
