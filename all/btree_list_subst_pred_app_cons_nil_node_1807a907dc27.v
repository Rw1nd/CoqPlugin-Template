(* Source: extracted_lemmas-gpt/Huffman/Huffman_19_theories_SubstPred.v
   Target lemma: subst_pred_node_right_congr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1807a907dc27.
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

Lemma subst_pred_any_singleton :
  forall t u : btree A,
    subst_pred (cons t nil) (cons u nil) t u.
Proof.
  intros t u.
  exact (subst_pred_id t u nil nil).
Qed.

Lemma subst_pred_refl_singleton :
  forall t : btree A,
    subst_pred (cons t nil) (cons t nil) t t.
Proof.
  intro t.
  apply subst_pred_any_singleton.
Qed.

Lemma subst_pred_node_congr :
  forall
    (l1 l2 l3 l4 : list (btree A))
    (t1 t2 t3 t4 : btree A),
    subst_pred l1 l2 t1 t2 ->
    subst_pred l3 l4 t3 t4 ->
    subst_pred (app l1 l3) (app l2 l4) (@node A t1 t3) (@node A t2 t4).
Proof.
  intros l1 l2 l3 l4 t1 t2 t3 t4 H12 H34.
  exact (subst_pred_node t1 t2 t3 t4 l1 l2 l3 l4 nil nil H12 H34).
Qed.


(* Extracted target lemma. *)
Lemma subst_pred_node_right_congr :
  forall (s t u : btree A) (l1 l2 : list (btree A)),
    subst_pred l1 l2 t u ->
    subst_pred (app l1 (cons s nil)) (app l2 (cons s nil))
      (@node A t s) (@node A u s).
Proof.
  intros s t u l1 l2 H.
  apply subst_pred_node_congr.
  - exact H.
  - apply subst_pred_refl_singleton.
Qed.

End SubstPredFacts.
End CoqLoad_1807a907dc27.
