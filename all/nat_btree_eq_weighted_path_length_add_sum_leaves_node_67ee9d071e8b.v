(* Source: extracted_lemmas-gpt/Huffman/Huffman_4_theories_WeightTree.v
   Target lemma: weighted_path_length_node
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_67ee9d071e8b.
From Coq Require Import ArithRing Sorting.Permutation.

From Huffman Require Export BTree Ordered.

From Coq Require Import Lists.List Lia PeanoNat.

Import ListNotations.

Section HuffmanFacts.

Variable A : Type.

Variable f : A -> nat.

Fixpoint sum_leaves (t : btree A) : nat :=
  match t with
  | leaf n => f n
  | node t1 t2 => sum_leaves t1 + sum_leaves t2
  end.

Fixpoint weight_tree (t : btree A) : nat :=
  match t with
  | leaf n => 0
  | node t1 t2 =>
      sum_leaves t1 + weight_tree t1 + (sum_leaves t2 + weight_tree t2)
  end.

Definition sum_order (x y : btree A) : Prop := sum_leaves x <= sum_leaves y.

Definition weight_tree_list (l : list (btree A)) : nat :=
  fold_right (fun x : btree A => plus (weight_tree x)) 0 l.

Definition le_sum (x y : btree A) : bool := sum_leaves x <=? sum_leaves y.

Definition sum_leaves_list : list (btree A) -> nat :=
  fold_right (fun x : btree A => plus (sum_leaves x)) 0.

Definition leaf_weight_list : list A -> nat :=
  fold_right (fun x : A => plus (f x)) 0.

Fixpoint leaves (t : btree A) : list A :=
  match t with
  | leaf a => [a]
  | node t1 t2 => leaves t1 ++ leaves t2
  end.

Definition leaves_forest : list (btree A) -> list A :=
  fold_right (fun t acc => leaves t ++ acc) [].

Fixpoint weighted_path_length_from (d : nat) (t : btree A) : nat :=
  match t with
  | leaf a => f a * d
  | node t1 t2 =>
      weighted_path_length_from (S d) t1 +
      weighted_path_length_from (S d) t2
  end.

Definition weighted_path_length (t : btree A) : nat :=
  weighted_path_length_from 0 t.

Fixpoint internal_weight_sum (t : btree A) : nat :=
  match t with
  | leaf _ => 0
  | node t1 t2 =>
      sum_leaves (node t1 t2) + internal_weight_sum t1 + internal_weight_sum t2
  end.

Lemma weighted_path_length_from_spec :
  forall t d,
    weighted_path_length_from d t = weight_tree t + d * sum_leaves t.
Proof.
  induction t as [a|t1 IH1 t2 IH2]; intro d; simpl.
  - ring.
  - rewrite IH1, IH2.
    ring.
Qed.

Lemma weighted_path_length_spec :
  forall t : btree A,
    weighted_path_length t = weight_tree t.
Proof.
  intro t.
  unfold weighted_path_length.
  rewrite (weighted_path_length_from_spec t 0).
  simpl.
  ring.
Qed.


(* Extracted target lemma. *)
Lemma weighted_path_length_node :
  forall t1 t2 : btree A,
    weighted_path_length (node t1 t2) =
    weighted_path_length t1 + weighted_path_length t2 + sum_leaves t1 + sum_leaves t2.
Proof.
  intros t1 t2.
  repeat rewrite weighted_path_length_spec.
  simpl.
  ring.
Qed.

End HuffmanFacts.
End CoqLoad_67ee9d071e8b.
