(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ai_perm_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_58720daaeefa.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia PeanoNat.

Import ListNotations.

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


(* Extracted target lemma. *)
Lemma ai_perm_app :
  forall {X : Type} (l1 l1' l2 l2' : list X),
    Permutation l1 l1' ->
    Permutation l2 l2' ->
    Permutation (l1 ++ l2) (l1' ++ l2').
Proof.
  intros X l1 l1' l2 l2' H1 H2.
  eapply perm_trans.
  - apply ai_perm_app_head. exact H2.
  - apply ai_perm_app_tail. exact H1.
Qed.

End CoqLoad_58720daaeefa.
