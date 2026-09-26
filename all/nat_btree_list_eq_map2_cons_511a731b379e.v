(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_map2_cons_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_511a731b379e.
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
Lemma huff_map2_cons_cons :
  forall (C : Type) (g : nat -> btree A -> C) a l1 t l2,
    map2 g (a :: l1) (t :: l2) = g a t :: map2 g l1 l2.
Proof.
  reflexivity.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_511a731b379e.
