(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: pbfree_nonempty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e7567690de25.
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
Lemma pbfree_nonempty :
  forall l : list bool, forall t : pbtree A, pbfree l t -> exists b l1, l = b :: l1.
Proof.
  intros l t H.
  inversion H; subst; eauto.
Qed.

End PBTreeFacts.
End CoqLoad_e7567690de25.
