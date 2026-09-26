(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_cost_at_depth_swap_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ff990f4000fb.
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

Lemma huff_sum_leaves_swap_eq :
  forall t1 t2,
    sum_leaves f (node t1 t2) = sum_leaves f (node t2 t1).
Proof.
  intros t1 t2.
  simpl.
  apply Nat.add_comm.
Qed.

Lemma huff_weight_tree_swap_eq :
  forall t1 t2,
    weight_tree f (node t1 t2) = weight_tree f (node t2 t1).
Proof.
  intros t1 t2.
  simpl.
  ring.
Qed.

Definition huff_cost_at_depth (a : nat) (t : btree A) : nat :=
  a * sum_leaves f t + weight_tree f t.


(* Extracted target lemma. *)
Lemma huff_cost_at_depth_swap_eq :
  forall a t1 t2,
    huff_cost_at_depth a (node t1 t2) = huff_cost_at_depth a (node t2 t1).
Proof.
  intros a t1 t2.
  unfold huff_cost_at_depth.
  rewrite huff_sum_leaves_swap_eq.
  rewrite huff_weight_tree_swap_eq.
  reflexivity.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_ff990f4000fb.
