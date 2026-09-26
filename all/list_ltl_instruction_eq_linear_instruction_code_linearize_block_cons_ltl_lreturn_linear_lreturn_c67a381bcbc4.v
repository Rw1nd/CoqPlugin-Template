(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_block_lreturn
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c67a381bcbc4.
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
Lemma linz_linearize_block_lreturn :
  forall b k,
    linearize_block (LTL.Lreturn :: b) k =
    Linear.Lreturn :: k.
Proof.
  reflexivity.
Qed.

End CoqLoad_c67a381bcbc4.
