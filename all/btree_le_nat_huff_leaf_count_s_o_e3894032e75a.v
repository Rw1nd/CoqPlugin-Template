(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_leaf_count_positive
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e3894032e75a.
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


(* Extracted target lemma. *)
Lemma huff_leaf_count_positive :
  forall (A : Type) (t : btree A),
    1 <= huff_leaf_count t.
Proof.
  intros A t.
  induction t.
  - simpl. lia.
  - simpl. lia.
Qed.

End CoqLoad_e3894032e75a.
