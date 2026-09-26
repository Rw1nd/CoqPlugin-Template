(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: pbfree_pbnode_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4680ec918373.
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


(* Extracted target lemma. *)
Lemma pbfree_pbnode_false :
  forall b c : pbtree A, forall l : list bool, pbfree l b -> pbfree (false :: l) (pbnode b c).
Proof.
  intros b c l H.
  apply pbfree_node1.
  exact H.
Qed.

End PBTreeFacts.
End CoqLoad_4680ec918373.
