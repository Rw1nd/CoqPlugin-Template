(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_nat_list_sum_app_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_240f1b003177.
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
Lemma huff_nat_list_sum_app_eq :
  forall l1 l2,
    huff_nat_list_sum (app l1 l2) = huff_nat_list_sum l1 + huff_nat_list_sum l2.
Proof.
  induction l1 as [|x l1 IH]; intro l2; simpl.
  - reflexivity.
  - rewrite IH. ring.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_240f1b003177.
