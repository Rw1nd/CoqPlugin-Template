(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_block_ltailcall
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1c693808b1ff.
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
Lemma linz_linearize_block_ltailcall :
  forall sg ros b k,
    linearize_block (LTL.Ltailcall sg ros :: b) k =
    Linear.Ltailcall sg ros :: k.
Proof.
  reflexivity.
Qed.

End CoqLoad_1c693808b1ff.
