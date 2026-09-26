(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_block_branch_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b68e33abe850.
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
Lemma linz_linearize_block_branch_true :
  forall s b k,
    starts_with s k = true ->
    linearize_block (LTL.Lbranch s :: b) k = k.
Proof.
  intros s b k H.
  simpl.
  unfold add_branch.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_b68e33abe850.
