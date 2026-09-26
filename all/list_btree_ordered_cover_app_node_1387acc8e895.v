(* Source: extracted_lemmas-gpt/Huffman/Huffman_11_theories_OrderedCover.v
   Target lemma: oc_reassoc_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1387acc8e895.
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


(* Extracted target lemma. *)
Lemma oc_reassoc_right :
  forall (l1 l2 l3 : list (btree A)) (t1 t2 t3 : btree A),
    ordered_cover l1 t1 ->
    ordered_cover l2 t2 ->
    ordered_cover l3 t3 ->
    ordered_cover (app l1 (app l2 l3)) (node t1 (node t2 t3)).
Proof.
  intros l1 l2 l3 t1 t2 t3 H1 H2 H3.
  refine (ordered_cover_node t1 (node t2 t3) l1 (app l2 l3) nil H1 _).
  exact (ordered_cover_node t2 t3 l2 l3 nil H2 H3).
Qed.

End OrderedCoverFacts.
End CoqLoad_1387acc8e895.
