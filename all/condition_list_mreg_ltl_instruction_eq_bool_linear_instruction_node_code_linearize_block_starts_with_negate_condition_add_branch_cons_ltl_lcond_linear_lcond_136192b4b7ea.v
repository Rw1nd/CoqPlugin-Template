(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_block_lcond
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_136192b4b7ea.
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
Lemma linz_linearize_block_lcond :
  forall cond args s1 s2 b k,
    linearize_block (LTL.Lcond cond args s1 s2 :: b) k =
    if starts_with s1 k
    then Linear.Lcond (negate_condition cond) args s2 :: add_branch s1 k
    else Linear.Lcond cond args s1 :: add_branch s2 k.
Proof.
  reflexivity.
Qed.

End CoqLoad_136192b4b7ea.
