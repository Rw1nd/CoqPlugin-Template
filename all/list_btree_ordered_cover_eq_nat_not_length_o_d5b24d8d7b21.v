(* Source: extracted_lemmas-gpt/Huffman/Huffman_11_theories_OrderedCover.v
   Target lemma: oc_length_not_zero
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d5b24d8d7b21.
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

Lemma oc_nonempty :
  forall (l : list (btree A)) (t : btree A),
    ordered_cover l t ->
    exists x l', l = cons x l'.
Proof.
  intros l t H.
  induction H as [t l0 | t1 t2 l1 l2 l3 H1 IH1 H2 IH2].
  - exists t, nil. reflexivity.
  - destruct IH1 as [x [l' Hl]].
    exists x, (app l' l2).
    subst l1. simpl. reflexivity.
Qed.

Lemma oc_length_S :
  forall (l : list (btree A)) (t : btree A),
    ordered_cover l t ->
    exists n, length l = S n.
Proof.
  intros l t H.
  destruct (oc_nonempty l t H) as [x [l' Hl]].
  subst l.
  exists (length l').
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma oc_length_not_zero :
  forall (l : list (btree A)) (t : btree A),
    ordered_cover l t ->
    length l <> O.
Proof.
  intros l t H Hl.
  destruct (oc_length_S l t H) as [n Hn].
  rewrite Hn in Hl.
  discriminate Hl.
Qed.

End OrderedCoverFacts.
End CoqLoad_d5b24d8d7b21.
