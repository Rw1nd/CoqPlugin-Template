(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_cover_min_unique_weight
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2711cb502b95.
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
Lemma huff_cover_min_unique_weight :
  forall (A : Type) (f : A -> nat) (l : list (btree A)) (t1 t2 : btree A),
    cover_min f l t1 ->
    cover_min f l t2 ->
    weight_tree f t1 = weight_tree f t2.
Proof.
  intros A f l t1 t2 Hmin1 Hmin2.
  destruct Hmin1 as [Hc1 Hleast1].
  destruct Hmin2 as [Hc2 Hleast2].
  specialize (Hleast1 t2 Hc2).
  specialize (Hleast2 t1 Hc1).
  lia.
Qed.

End CoqLoad_2711cb502b95.
