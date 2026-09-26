(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_cost_at_depth_S_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9fbff67fb1b6.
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

Definition huff_cost_at_depth (a : nat) (t : btree A) : nat :=
  a * sum_leaves f t + weight_tree f t.


(* Extracted target lemma. *)
Lemma huff_cost_at_depth_S_eq :
  forall a t,
    huff_cost_at_depth (S a) t = huff_cost_at_depth a t + sum_leaves f t.
Proof.
  intros a t.
  unfold huff_cost_at_depth.
  simpl.
  ring.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_9fbff67fb1b6.
