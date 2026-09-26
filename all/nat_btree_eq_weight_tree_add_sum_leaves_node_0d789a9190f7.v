(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_weight_tree_node
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0d789a9190f7.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia.

Import ListNotations.

Definition cover_min {A : Type} (f : A -> nat) (l : list (btree A)) (t1 : btree A) : Prop :=
  cover l t1 /\
  (forall t2 : btree A, cover l t2 -> weight_tree f t1 <= weight_tree f t2).

Arguments cover_min {A} f l t1.

Fixpoint huff_leaf_count {A : Type} (t : btree A) : nat :=
  match t with
  | leaf _ => 1
  | node t1 t2 => huff_leaf_count t1 + huff_leaf_count t2
  end.

Fixpoint huff_forest_leaf_count {A : Type} (l : list (btree A)) : nat :=
  match l with
  | [] => 0
  | t :: l' => huff_leaf_count t + huff_forest_leaf_count l'
  end.

Fixpoint huff_forest_sum_leaves {A : Type} (f : A -> nat) (l : list (btree A)) : nat :=
  match l with
  | [] => 0
  | t :: l' => sum_leaves f t + huff_forest_sum_leaves f l'
  end.


(* Extracted target lemma. *)
Lemma huff_weight_tree_node :
  forall (A : Type) (f : A -> nat) (t1 t2 : btree A),
    weight_tree f (node t1 t2) =
      sum_leaves f t1 + weight_tree f t1 +
      (sum_leaves f t2 + weight_tree f t2).
Proof.
  reflexivity.
Qed.

End CoqLoad_0d789a9190f7.
