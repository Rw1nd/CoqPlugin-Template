(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_block_cond_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d4810b567fa7.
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
Lemma linz_linearize_block_cond_true :
  forall cond args s1 s2 b k,
    starts_with s1 k = true ->
    linearize_block (LTL.Lcond cond args s1 s2 :: b) k =
    Linear.Lcond (negate_condition cond) args s2 :: k.
Proof.
  intros cond args s1 s2 b k H.
  simpl.
  rewrite H.
  unfold add_branch.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_d4810b567fa7.
