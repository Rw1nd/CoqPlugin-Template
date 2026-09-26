(* Source: extracted_lemmas-gpt/Huffman/Huffman_11_theories_OrderedCover.v
   Target lemma: oc_node_length_one
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d60a59df1db5.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover.

Section OrderedCoverListFacts.

Variable X : Type.

Lemma oc_app_eq_singleton_inv :
  forall (l1 l2 : list X) (x : X),
    app l1 l2 = cons x nil ->
    (l1 = nil /\ l2 = cons x nil) \/
    (l1 = cons x nil /\ l2 = nil).
Proof.
  intros l1 l2 x H.
  destruct l1 as [| a l1'].
  - left. split.
    + reflexivity.
    + exact H.
  - destruct l1' as [| b l1''].
    + simpl in H. inversion H. subst. right. split; reflexivity.
    + simpl in H. discriminate H.
Qed.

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

Lemma oc_singleton_inv :
  forall (u t : btree A),
    ordered_cover (cons u nil) t ->
    u = t.
Proof.
  intros u t H.
  remember (cons u nil) as l eqn:Hl.
  induction H as [t l0 | t1 t2 l1 l2 l3 H1 IH1 H2 IH2].
  - inversion Hl. reflexivity.
  - destruct (oc_nonempty l1 t1 H1) as [x1 [l1' E1]].
    destruct (oc_nonempty l2 t2 H2) as [x2 [l2' E2]].
    subst l1 l2.
    destruct (@oc_app_eq_singleton_inv (btree A) (cons x1 l1') (cons x2 l2') u Hl)
      as [[Hnil _] | [_ Hnil]].
    + discriminate Hnil.
    + discriminate Hnil.
Qed.

Lemma oc_length_one_inv :
  forall (l : list (btree A)) (t : btree A),
    ordered_cover l t ->
    length l = S O ->
    l = cons t nil.
Proof.
  intros l t H.
  destruct l as [| u l'].
  - simpl. discriminate.
  - destruct l' as [| v l''].
    + intro Hlen.
      apply oc_singleton_inv in H.
      subst u.
      reflexivity.
    + simpl. discriminate.
Qed.


(* Extracted target lemma. *)
Lemma oc_node_length_one :
  forall (l : list (btree A)) (t1 t2 : btree A),
    ordered_cover l (node t1 t2) ->
    length l = S O ->
    l = cons (node t1 t2) nil.
Proof.
  intros l t1 t2 Hcov Hlen.
  apply oc_length_one_inv with (t := node t1 t2); assumption.
Qed.

End OrderedCoverFacts.
End CoqLoad_d60a59df1db5.
