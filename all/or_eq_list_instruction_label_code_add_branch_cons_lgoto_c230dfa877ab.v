(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_add_branch_eq_or_goto
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c230dfa877ab.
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
Lemma linz_add_branch_eq_or_goto :
  forall s k,
    add_branch s k = k \/ add_branch s k = Linear.Lgoto s :: k.
Proof.
  intros s k.
  unfold add_branch.
  destruct (starts_with s k).
  - left; reflexivity.
  - right; reflexivity.
Qed.

End CoqLoad_c230dfa877ab.
