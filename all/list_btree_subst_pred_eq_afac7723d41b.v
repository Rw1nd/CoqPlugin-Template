(* Source: extracted_lemmas-gpt/Huffman/Huffman_19_theories_SubstPred.v
   Target lemma: subst_pred_same_lists
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_afac7723d41b.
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

Lemma app_eq_app_same_length :
  forall (X : Type) (l1 l2 l3 l4 : list X),
    length l1 = length l2 ->
    app l1 l3 = app l2 l4 ->
    l1 = l2 /\ l3 = l4.
Proof.
  intros X l1.
  induction l1 as [| a l1 IH]; intros l2 l3 l4 Hlen Heq.
  - destruct l2 as [| b l2].
    + simpl in Heq. split.
      * reflexivity.
      * exact Heq.
    + simpl in Hlen. discriminate Hlen.
  - destruct l2 as [| b l2].
    + simpl in Hlen. discriminate Hlen.
    + simpl in Hlen.
      injection Hlen as Hlen'.
      simpl in Heq.
      injection Heq as Hab Heq'.
      subst b.
      destruct (IH l2 l3 l4 Hlen' Heq') as [H12 H34].
      split.
      * f_equal. exact H12.
      * exact H34.
Qed.

Lemma subst_pred_eq_trees :
  forall l1 l2 t u,
    subst_pred l1 l2 t u ->
    l1 = l2 ->
    t = u.
Proof.
  intros l1 l2 t u H.
  induction H as
    [t1 t2 m1 m2
    | t1 t2 t3 t4 l1 l2 l3 l4 m1 m2 H12 IH12 H34 IH34];
    intro Heq.
  - inversion Heq. reflexivity.
  - destruct
      (app_eq_app_same_length (btree A) l1 l2 l3 l4
         (subst_pred_length _ _ _ _ H12) Heq)
      as [Heq12 Heq34].
    specialize (IH12 Heq12).
    specialize (IH34 Heq34).
    subst.
    reflexivity.
Qed.


(* Extracted target lemma. *)
Theorem subst_pred_same_lists :
  forall l t u,
    subst_pred l l t u ->
    t = u.
Proof.
  intros l t u H.
  apply subst_pred_eq_trees with (l1 := l) (l2 := l).
  - exact H.
  - reflexivity.
Qed.

End SubstPredFacts.
End CoqLoad_afac7723d41b.
