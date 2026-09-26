(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_sum_leaves_swap_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ac51cd3feae5.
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
Lemma huff_sum_leaves_swap_eq :
  forall t1 t2,
    sum_leaves f (node t1 t2) = sum_leaves f (node t2 t1).
Proof.
  intros t1 t2.
  simpl.
  apply Nat.add_comm.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_ac51cd3feae5.
