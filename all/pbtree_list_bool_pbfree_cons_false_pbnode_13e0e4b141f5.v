(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: pbfree_pbnode_false_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_13e0e4b141f5.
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

Lemma pbfree_pbnode_cases :
  forall s : list bool, forall b c : pbtree A,
    pbfree s (pbnode b c) ->
    (exists l, s = false :: l /\ pbfree l b) \/
    (exists l, s = true :: l /\ pbfree l c).
Proof.
  intros s b c H.
  inversion H; subst.
  - left. eauto.
  - right. eauto.
Qed.


(* Extracted target lemma. *)
Lemma pbfree_pbnode_false_inv :
  forall b c : pbtree A, forall l : list bool, pbfree (false :: l) (pbnode b c) -> pbfree l b.
Proof.
  intros b c l H.
  apply pbfree_pbnode_cases in H.
  destruct H as [[l' [Heq Hfree]] | [l' [Heq Hfree]]].
  - inversion Heq; subst.
    exact Hfree.
  - discriminate.
Qed.

End PBTreeFacts.
End CoqLoad_13e0e4b141f5.
