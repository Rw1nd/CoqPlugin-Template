(* Source: extracted_lemmas-gpt/Huffman/Huffman_11_theories_OrderedCover.v
   Target lemma: oc_in_app_subtree_node
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5e6789bd328c.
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

Lemma oc_in_subtree :
  forall (u : btree A) (l : list (btree A)) (t : btree A),
    ordered_cover l t ->
    In u l ->
    oc_subtree u t.
Proof.
  intros u l t Hcov.
  induction Hcov as [t l0 | t1 t2 l1 l2 l3 H1 IH1 H2 IH2]; intros Hin.
  - simpl in Hin.
    destruct Hin as [Hu | Hin].
    + subst u. apply oc_subtree_refl.
    + contradiction.
  - apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    + apply oc_subtree_left. apply IH1. exact Hin.
    + apply oc_subtree_right. apply IH2. exact Hin.
Qed.

Lemma oc_in_left_subtree :
  forall (u : btree A) (l1 : list (btree A)) (t1 t2 : btree A),
    ordered_cover l1 t1 ->
    In u l1 ->
    oc_subtree u (node t1 t2).
Proof.
  intros u l1 t1 t2 Hcov Hin.
  apply oc_subtree_left.
  apply oc_in_subtree with (l := l1).
  - exact Hcov.
  - exact Hin.
Qed.

Lemma oc_in_right_subtree :
  forall (u : btree A) (l2 : list (btree A)) (t1 t2 : btree A),
    ordered_cover l2 t2 ->
    In u l2 ->
    oc_subtree u (node t1 t2).
Proof.
  intros u l2 t1 t2 Hcov Hin.
  apply oc_subtree_right.
  apply oc_in_subtree with (l := l2).
  - exact Hcov.
  - exact Hin.
Qed.


(* Extracted target lemma. *)
Lemma oc_in_app_subtree_node :
  forall (u : btree A) (l1 l2 : list (btree A)) (t1 t2 : btree A),
    ordered_cover l1 t1 ->
    ordered_cover l2 t2 ->
    In u (app l1 l2) ->
    oc_subtree u (node t1 t2).
Proof.
  intros u l1 l2 t1 t2 H1 H2 Hin.
  apply in_app_or in Hin.
  destruct Hin as [Hin | Hin].
  - apply oc_in_left_subtree with (l1 := l1); assumption.
  - apply oc_in_right_subtree with (l2 := l2); assumption.
Qed.

End OrderedCoverFacts.
End CoqLoad_5e6789bd328c.
