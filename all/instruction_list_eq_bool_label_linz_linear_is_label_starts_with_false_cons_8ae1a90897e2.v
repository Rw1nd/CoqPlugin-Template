(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_starts_with_nonlabel
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8ae1a90897e2.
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
Lemma linz_starts_with_nonlabel :
  forall lbl i k,
    linz_linear_is_label i = false ->
    starts_with lbl (i :: k) = false.
Proof.
  intros lbl i k H.
  destruct i; simpl in *; try discriminate; reflexivity.
Qed.

End CoqLoad_8ae1a90897e2.
