(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_fold_left_plus_nat_list_sum_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_88f6cd692870.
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
Lemma huff_fold_left_plus_nat_list_sum_eq :
  forall l a,
    fold_left plus l a = a + huff_nat_list_sum l.
Proof.
  induction l as [|x l IH]; intros a; simpl.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. ring.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_88f6cd692870.
