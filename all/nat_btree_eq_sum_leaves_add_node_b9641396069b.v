(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_sum_leaves_node_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b9641396069b.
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
Lemma huff_sum_leaves_node_eq :
  forall t1 t2,
    sum_leaves f (node t1 t2) = sum_leaves f t1 + sum_leaves f t2.
Proof.
  reflexivity.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_b9641396069b.
