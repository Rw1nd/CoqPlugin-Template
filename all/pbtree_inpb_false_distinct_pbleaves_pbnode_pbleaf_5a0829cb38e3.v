(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: distinct_pbleaves_pbnode_leaf_disjoint
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5a0829cb38e3.
From Coq Require Import List Compare_dec Sorting.Permutation.

From Huffman Require Import AuxLib Code Build ISort UniqueKey PBTree.

Import ListNotations.

Set Implicit Arguments.

Section PBTreeFacts.

Context {A : Type}.

Variable empty : A.

Definition prefix_false_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, false :: b1)
  end.

Definition prefix_true_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, true :: b1)
  end.

Lemma distinct_pbleaves_pbnode_disjoint :
  forall l r t0 : pbtree A,
    distinct_pbleaves (pbnode l r) -> inpb t0 l -> inpb t0 r -> False.
Proof.
  intros l r t0 H Hl Hr.
  apply (H t0 l r).
  - constructor.
  - exact Hl.
  - exact Hr.
Qed.


(* Extracted target lemma. *)
Lemma distinct_pbleaves_pbnode_leaf_disjoint :
  forall l r : pbtree A, forall a : A,
    distinct_pbleaves (pbnode l r) ->
    inpb (pbleaf a) l -> inpb (pbleaf a) r -> False.
Proof.
  intros l r a H Hl Hr.
  eapply distinct_pbleaves_pbnode_disjoint; eauto.
Qed.

End PBTreeFacts.
End CoqLoad_5a0829cb38e3.
