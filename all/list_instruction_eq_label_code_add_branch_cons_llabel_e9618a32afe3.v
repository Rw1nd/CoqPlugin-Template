(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_add_branch_label_head
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e9618a32afe3.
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

Lemma linz_starts_with_label_eq :
  forall lbl k,
    starts_with lbl (Linear.Llabel lbl :: k) = true.
Proof.
  intros lbl k.
  simpl.
  destruct (peq lbl lbl).
  - reflexivity.
  - contradiction n; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma linz_add_branch_label_head :
  forall s k,
    add_branch s (Linear.Llabel s :: k) = Linear.Llabel s :: k.
Proof.
  intros s k.
  unfold add_branch.
  rewrite linz_starts_with_label_eq.
  reflexivity.
Qed.

End CoqLoad_e9618a32afe3.
