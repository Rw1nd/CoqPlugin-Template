(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_cover_from_merged_forest_swapped
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c53df1df7783.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia.

Import ListNotations.

Definition cover_min {A : Type} (f : A -> nat) (l : list (btree A)) (t1 : btree A) : Prop :=
  cover l t1 /\
  (forall t2 : btree A, cover l t2 -> weight_tree f t1 <= weight_tree f t2).

Arguments cover_min {A} f l t1.


(* Extracted target lemma. *)
Lemma huff_cover_from_merged_forest_swapped :
  forall (A : Type) (t1 t2 : btree A) (l : list (btree A)) (t : btree A),
    cover (node t1 t2 :: l) t ->
    cover (t2 :: t1 :: l) t.
Proof.
  intros A t1 t2 l t Hc.
  eapply cover_node.
  - apply perm_swap.
  - exact Hc.
Qed.

End CoqLoad_c53df1df7783.
