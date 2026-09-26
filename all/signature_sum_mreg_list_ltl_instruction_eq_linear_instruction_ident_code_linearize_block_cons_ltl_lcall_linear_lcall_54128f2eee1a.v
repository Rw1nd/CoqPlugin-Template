(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_block_lcall
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_54128f2eee1a.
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
Lemma linz_linearize_block_lcall :
  forall sg ros b k,
    linearize_block (LTL.Lcall sg ros :: b) k =
    Linear.Lcall sg ros :: linearize_block b k.
Proof.
  reflexivity.
Qed.

End CoqLoad_54128f2eee1a.
