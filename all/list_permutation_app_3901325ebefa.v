(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ai_perm_app_head
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3901325ebefa.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia PeanoNat.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ai_perm_app_head :
  forall {X : Type} (l1 l2 l2' : list X),
    Permutation l2 l2' ->
    Permutation (l1 ++ l2) (l1 ++ l2').
Proof.
  intros X l1.
  induction l1 as [|a l1 IH]; intros l2 l2' Hperm; simpl.
  - exact Hperm.
  - apply perm_skip. apply IH. exact Hperm.
Qed.

End CoqLoad_3901325ebefa.
