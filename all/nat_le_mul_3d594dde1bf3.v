(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_mul_le_compat_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3d594dde1bf3.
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
Lemma huff_mul_le_compat_left :
  forall a b c,
    b <= c ->
    a * b <= a * c.
Proof.
  intros a b c Hbc.
  induction a as [|a IHa]; simpl.
  - apply Nat.le_refl.
  - apply Nat.add_le_mono; assumption.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_3d594dde1bf3.
