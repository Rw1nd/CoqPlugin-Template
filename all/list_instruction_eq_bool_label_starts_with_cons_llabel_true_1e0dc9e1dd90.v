(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_starts_with_label_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1e0dc9e1dd90.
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

End CoqLoad_1e0dc9e1dd90.
