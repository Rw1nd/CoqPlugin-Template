(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_transf_fundef_internal
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bb7b42f6a3ff.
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
Lemma linz_transf_fundef_internal :
  forall f tf,
    transf_function f = OK tf ->
    transf_fundef (AST.Internal f) = OK (AST.Internal tf).
Proof.
  intros f tf H.
  unfold transf_fundef.
  simpl.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_bb7b42f6a3ff.
