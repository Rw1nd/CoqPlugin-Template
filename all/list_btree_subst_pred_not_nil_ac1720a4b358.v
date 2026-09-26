(* Source: extracted_lemmas-gpt/Huffman/Huffman_19_theories_SubstPred.v
   Target lemma: subst_pred_nil_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ac1720a4b358.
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


(* Extracted target lemma. *)
Lemma subst_pred_nil_left :
  forall l2 t u,
    ~ subst_pred nil l2 t u.
Proof.
  intros l2 t u H.
  destruct (subst_pred_cons_left _ _ _ _ H) as [x [xs Hx]].
  discriminate Hx.
Qed.

End SubstPredFacts.
End CoqLoad_ac1720a4b358.
