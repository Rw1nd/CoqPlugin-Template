(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_node_some_starts_with
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cc3ec3b68e19.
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
Lemma linz_linearize_node_some_starts_with :
  forall f pc b k,
    (LTL.fn_code f) ! pc = Some b ->
    starts_with pc (linearize_node f pc k) = true.
Proof.
  intros f pc b k H.
  unfold linearize_node.
  rewrite H.
  simpl.
  apply linz_starts_with_label_eq.
Qed.

End CoqLoad_cc3ec3b68e19.
