(* Source: extracted_lemmas-gpt/Huffman/Huffman_11_theories_OrderedCover.v
   Target lemma: oc_node_has_nontrivial_cover
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b483ee91d4ae.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover.

Section OrderedCoverListFacts.

Variable X : Type.

End OrderedCoverListFacts.

Section OrderedCoverFacts.

Variable A : Type.

(* The upstream extraction expects an [ordered_cover] inductive with the
   constructor names used throughout this file. Some environments only provide
   [cover], so we define the minimal ordered variant here. *)
Inductive ordered_cover : list (btree A) -> btree A -> Prop :=
| ordered_cover_one : forall t (l0 : list (btree A)),
    ordered_cover (cons t nil) t
| ordered_cover_node : forall t1 t2 l1 l2 (l3 : list (btree A)),
    ordered_cover l1 t1 ->
    ordered_cover l2 t2 ->
    ordered_cover (app l1 l2) (node t1 t2).

Inductive oc_subtree : btree A -> btree A -> Prop :=
| oc_subtree_refl :
    forall t : btree A, oc_subtree t t
| oc_subtree_left :
    forall (u t1 t2 : btree A),
      oc_subtree u t1 -> oc_subtree u (node t1 t2)
| oc_subtree_right :
    forall (u t1 t2 : btree A),
      oc_subtree u t2 -> oc_subtree u (node t1 t2).

Lemma oc_children_cover :
  forall t1 t2 : btree A,
    ordered_cover (cons t1 (cons t2 nil)) (node t1 t2).
Proof.
  intros t1 t2.
  refine (ordered_cover_node t1 t2 (cons t1 nil) (cons t2 nil) nil _ _).
  - exact (ordered_cover_one t1 nil).
  - exact (ordered_cover_one t2 nil).
Qed.


(* Extracted target lemma. *)
Lemma oc_node_has_nontrivial_cover :
  forall t1 t2 : btree A,
    exists l,
      ordered_cover l (node t1 t2) /\
      l <> cons (node t1 t2) nil.
Proof.
  intros t1 t2.
  exists (cons t1 (cons t2 nil)).
  split.
  - apply oc_children_cover.
  - discriminate.
Qed.

End OrderedCoverFacts.
End CoqLoad_b483ee91d4ae.
