(* Source: extracted_lemmas-gpt/Huffman/Huffman_11_theories_OrderedCover.v
   Target lemma: oc_subtree_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7ddd80832e68.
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
Lemma oc_subtree_trans :
  forall u v t : btree A,
    oc_subtree u v ->
    oc_subtree v t ->
    oc_subtree u t.
Proof.
  intros u v t Huv Hvt.
  revert u Huv.
  induction Hvt as [t | w t1 t2 Hsub IH | w t1 t2 Hsub IH]; intros u Huv.
  - exact Huv.
  - apply oc_subtree_left. apply IH. exact Huv.
  - apply oc_subtree_right. apply IH. exact Huv.
Qed.

End OrderedCoverFacts.
End CoqLoad_7ddd80832e68.
