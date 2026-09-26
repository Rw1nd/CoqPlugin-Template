(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_transf_fundef_external
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f5235a1a718e.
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
Lemma linz_transf_fundef_external :
  forall ef : AST.external_function,
    transf_fundef (AST.External ef) = OK (AST.External ef).
Proof.
  intros ef.
  unfold transf_fundef.
  simpl.
  reflexivity.
Qed.

End CoqLoad_f5235a1a718e.
