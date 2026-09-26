(* Source: extracted_lemmas-gpt/Huffman/Huffman_4_theories_WeightTree.v
   Target lemma: sum_leaves_list_leaves_forest
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bf9c96f24c54.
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

Lemma leaf_weight_list_app :
  forall xs ys : list A,
    leaf_weight_list (xs ++ ys) = leaf_weight_list xs + leaf_weight_list ys.
Proof.
  induction xs as [|x xs IH]; intros ys; simpl.
  - reflexivity.
  - rewrite IH.
    ring.
Qed.

Lemma sum_leaves_leaves :
  forall t : btree A,
    sum_leaves t = leaf_weight_list (leaves t).
Proof.
  induction t as [a|t1 IH1 t2 IH2]; simpl.
  - lia.
  - rewrite leaf_weight_list_app, IH1, IH2.
    reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma sum_leaves_list_leaves_forest :
  forall ts : list (btree A),
    sum_leaves_list ts = leaf_weight_list (leaves_forest ts).
Proof.
  induction ts as [|t ts IH]; simpl.
  - reflexivity.
  - rewrite IH, sum_leaves_leaves, leaf_weight_list_app.
    reflexivity.
Qed.

End HuffmanFacts.
End CoqLoad_bf9c96f24c54.
