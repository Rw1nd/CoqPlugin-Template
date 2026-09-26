(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ai_perm_app_tail
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8dde5f72bd98.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia PeanoNat.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ai_perm_app_tail :
  forall {X : Type} (l1 l1' l2 : list X),
    Permutation l1 l1' ->
    Permutation (l1 ++ l2) (l1' ++ l2).
Proof.
  intros X l1 l1' l2 Hperm.
  induction Hperm; simpl.
  - apply Permutation_refl.
  - apply perm_skip. exact IHHperm.
  - apply perm_swap.
  - eapply perm_trans; eassumption.
Qed.

End CoqLoad_8dde5f72bd98.
