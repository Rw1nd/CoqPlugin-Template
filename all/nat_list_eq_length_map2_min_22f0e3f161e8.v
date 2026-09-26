(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_map2_length_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_22f0e3f161e8.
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
Lemma huff_map2_length_eq :
  forall (B C : Type) (g : nat -> B -> C) l1 l2,
    length (map2 g l1 l2) = Nat.min (length l1) (length l2).
Proof.
  intros B C g l1.
  induction l1 as [|a l1 IH]; intros l2; destruct l2 as [|b l2]; simpl; try reflexivity.
  rewrite IH. reflexivity.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_22f0e3f161e8.
