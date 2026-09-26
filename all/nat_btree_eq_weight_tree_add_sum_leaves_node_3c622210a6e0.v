(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_weight_tree_node_compact_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c622210a6e0.
From Coq Require Import ArithRing Sorting.Permutation.

From Huffman Require Export WeightTree Ordered.

From Coq Require Import Lists.List.

Section HuffmanProd2ListLemmas.

Variable A : Type.

Variable f : A -> nat.

Fixpoint huff_nat_list_sum (l : list nat) : nat :=
  match l with
  | nil => 0
  | x :: l' => x + huff_nat_list_sum l'
  end.


(* Extracted target lemma. *)
Lemma huff_weight_tree_node_compact_eq :
  forall t1 t2,
    weight_tree f (node t1 t2) =
    weight_tree f t1 + weight_tree f t2 + sum_leaves f (node t1 t2).
Proof.
  intros t1 t2.
  simpl.
  ring.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_3c622210a6e0.
