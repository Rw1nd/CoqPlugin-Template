(* Source: extracted_lemmas-gpt/Huffman/Huffman_19_theories_SubstPred.v
   Target lemma: subst_pred_length_gt_1_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1db8f4d2fee0.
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


(* Extracted target lemma. *)
Lemma subst_pred_length_gt_1_inv :
  forall L1 L2 T U,
    subst_pred L1 L2 T U ->
    1 < length L1 ->
    exists t1 t2 t3 t4 l1 l2 l3 l4,
      T = @node A t1 t3 /\
      U = @node A t2 t4 /\
      L1 = app l1 l3 /\
      L2 = app l2 l4 /\
      subst_pred l1 l2 t1 t2 /\
      subst_pred l3 l4 t3 t4.
Proof.
  intros L1 L2 T U H.
  induction H as
    [t1 t2 m1 m2
    | t1 t2 t3 t4 l1 l2 l3 l4 m1 m2 H12 IH12 H34 IH34];
    intro Hlen.
  - simpl in Hlen.
    exfalso.
    (* In the [subst_pred_id] case, L1 is [cons _ nil], so the premise implies [1 < 1]. *)
    apply (Nat.lt_irrefl 1).
    exact Hlen.
  - exists t1, t2, t3, t4, l1, l2, l3, l4.
    repeat split; try reflexivity; assumption.
Qed.

End SubstPredFacts.
End CoqLoad_1db8f4d2fee0.
