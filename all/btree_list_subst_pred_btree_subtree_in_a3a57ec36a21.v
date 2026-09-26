(* Source: extracted_lemmas-gpt/Huffman/Huffman_19_theories_SubstPred.v
   Target lemma: subst_pred_target_subtree
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a3a57ec36a21.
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

Lemma In_app_or_local :
  forall (X : Type) (x : X) (l1 l2 : list X),
    In x (app l1 l2) ->
    In x l1 \/ In x l2.
Proof.
  intros X x l1.
  induction l1 as [| a l1 IH]; intros l2 H.
  - simpl in H. right. exact H.
  - simpl in H. destruct H as [H | H].
    + left. left. exact H.
    + destruct (IH l2 H) as [H1 | H2].
      * left. right. exact H1.
      * right. exact H2.
Qed.


(* Extracted target lemma. *)
Lemma subst_pred_target_subtree :
  forall x l1 l2 t u,
    subst_pred l1 l2 t u ->
    In x l2 ->
    btree_subtree x u.
Proof.
  intros x l1 l2 t u H.
  induction H as
    [t1 t2 m1 m2
    | t1 t2 t3 t4 l1 l2 l3 l4 m1 m2 H12 IH12 H34 IH34];
    intro HIn.
  - simpl in HIn.
    destruct HIn as [HIn | HIn].
    + subst x. apply btree_subtree_refl.
    + contradiction.
  - destruct (In_app_or_local (btree A) x l2 l4 HIn) as [HIn1 | HIn2].
    + apply btree_subtree_left.
      apply IH12.
      exact HIn1.
    + apply btree_subtree_right.
      apply IH34.
      exact HIn2.
Qed.

End SubstPredFacts.
End CoqLoad_a3a57ec36a21.
