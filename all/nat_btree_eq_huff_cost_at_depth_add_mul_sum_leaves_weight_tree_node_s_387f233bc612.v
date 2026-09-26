(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_cost_at_depth_node_split_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_387f233bc612.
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
Lemma huff_cost_at_depth_node_split_eq :
  forall a t1 t2,
    huff_cost_at_depth a (node t1 t2) =
    (S a) * sum_leaves f t1 + weight_tree f t1 +
    ((S a) * sum_leaves f t2 + weight_tree f t2).
Proof.
  intros a t1 t2.
  unfold huff_cost_at_depth.
  simpl.
  ring.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_387f233bc612.
