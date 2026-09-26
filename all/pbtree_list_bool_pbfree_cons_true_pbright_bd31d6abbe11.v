(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: pbfree_pbright_true_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bd31d6abbe11.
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

Lemma pbfree_pbright_cases :
  forall s : list bool, forall b : pbtree A,
    pbfree s (pbright b) ->
    (exists l, s = false :: l) \/ (exists l, s = true :: l /\ pbfree l b).
Proof.
  intros s b H.
  inversion H; subst.
  - left. eauto.
  - right. eauto.
Qed.


(* Extracted target lemma. *)
Lemma pbfree_pbright_true_inv :
  forall b : pbtree A, forall l : list bool, pbfree (true :: l) (pbright b) -> pbfree l b.
Proof.
  intros b l H.
  apply pbfree_pbright_cases in H.
  destruct H as [[l' Heq] | [l' [Heq Hfree]]].
  - discriminate.
  - inversion Heq; subst.
    exact Hfree.
Qed.

End PBTreeFacts.
End CoqLoad_bd31d6abbe11.
