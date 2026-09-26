(* Source: extracted_lemmas-gpt/Huffman/Huffman_19_theories_SubstPred.v
   Target lemma: subst_pred_singleton_iff_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9acb48747841.
From Huffman Require Import HeightPred.

Require Import Coq.Lists.List.

Section SubstPredFacts.

Variable A : Type.

Inductive subst_pred :
  list (btree A) -> list (btree A) -> btree A -> btree A -> Prop :=
  | subst_pred_id :
      forall (t1 t2 : btree A) (l1 l2 : list (btree A)),
      subst_pred (cons t1 nil) (cons t2 nil) t1 t2
  | subst_pred_node :
      forall
        (t1 t2 t3 t4 : btree A)
        (l1 l2 l3 l4 l5 l6 : list (btree A)),
      subst_pred l1 l2 t1 t2 ->
      subst_pred l3 l4 t3 t4 ->
      subst_pred (app l1 l3) (app l2 l4) (@node A t1 t3) (@node A t2 t4).

Inductive btree_subtree : btree A -> btree A -> Prop :=
  | btree_subtree_refl :
      forall t : btree A,
      btree_subtree t t
  | btree_subtree_left :
      forall (x l r : btree A),
      btree_subtree x l ->
      btree_subtree x (@node A l r)
  | btree_subtree_right :
      forall (x l r : btree A),
      btree_subtree x r ->
      btree_subtree x (@node A l r).

Lemma app_length_local :
  forall (X : Type) (l1 l2 : list X),
    length (app l1 l2) = length l1 + length l2.
Proof.
  intros X l1.
  induction l1 as [| a l1 IH]; intro l2.
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma subst_pred_length :
  forall l1 l2 t u,
    subst_pred l1 l2 t u ->
    length l1 = length l2.
Proof.
  intros l1 l2 t u H.
  induction H as
    [t1 t2 m1 m2
    | t1 t2 t3 t4 l1 l2 l3 l4 m1 m2 H12 IH12 H34 IH34].
  - reflexivity.
  - rewrite app_length_local.
    rewrite app_length_local.
    rewrite IH12.
    rewrite IH34.
    reflexivity.
Qed.

Lemma subst_pred_cons_left :
  forall l1 l2 t u,
    subst_pred l1 l2 t u ->
    exists x xs, l1 = cons x xs.
Proof.
  intros l1 l2 t u H.
  induction H as
    [t1 t2 m1 m2
    | t1 t2 t3 t4 l1 l2 l3 l4 m1 m2 H12 IH12 H34 IH34].
  - exists t1, nil. reflexivity.
  - destruct IH12 as [x [xs Hx]].
    subst l1.
    exists x, (app xs l3).
    reflexivity.
Qed.

Lemma subst_pred_singleton :
  forall l1 l2 t u,
    subst_pred l1 l2 t u ->
    length l1 = 1 ->
    l1 = cons t nil /\ l2 = cons u nil.
Proof.
  intros l1 l2 t u H.
  induction H as
    [t1 t2 m1 m2
    | t1 t2 t3 t4 l1 l2 l3 l4 m1 m2 H12 IH12 H34 IH34];
    intro Hlen.
  - split; reflexivity.
  - destruct (subst_pred_cons_left _ _ _ _ H12) as [x1 [xs1 Hx1]].
    destruct (subst_pred_cons_left _ _ _ _ H34) as [x3 [xs3 Hx3]].
    subst l1.
    subst l3.
    simpl in Hlen.
    destruct xs1.
    + simpl in Hlen. discriminate Hlen.
    + simpl in Hlen. discriminate Hlen.
Qed.

Lemma subst_pred_singleton_right :
  forall l1 l2 t u,
    subst_pred l1 l2 t u ->
    length l2 = 1 ->
    l1 = cons t nil /\ l2 = cons u nil.
Proof.
  intros l1 l2 t u H Hlen.
  apply subst_pred_singleton with (l1 := l1) (l2 := l2) (t := t) (u := u).
  - exact H.
  - rewrite (subst_pred_length _ _ _ _ H).
    exact Hlen.
Qed.


(* Extracted target lemma. *)
Lemma subst_pred_singleton_iff_right :
  forall l1 l2 t u,
    subst_pred l1 l2 t u ->
    (length l2 = 1 <-> l1 = cons t nil /\ l2 = cons u nil).
Proof.
  intros l1 l2 t u H.
  split.
  - apply subst_pred_singleton_right. exact H.
  - intros [H1 H2]. subst l2. reflexivity.
Qed.

End SubstPredFacts.
End CoqLoad_9acb48747841.
