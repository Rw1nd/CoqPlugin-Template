(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_forest_leaf_count_perm
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8f3fb918aca9.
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
Lemma huff_forest_leaf_count_perm :
  forall (A : Type) (l1 l2 : list (btree A)),
    Permutation l1 l2 ->
    huff_forest_leaf_count l1 = huff_forest_leaf_count l2.
Proof.
  intros A l1 l2 Hperm.
  induction Hperm; simpl; lia.
Qed.

End CoqLoad_8f3fb918aca9.
