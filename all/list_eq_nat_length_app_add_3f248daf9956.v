(* Source: extracted_lemmas-gpt/Huffman/Huffman_19_theories_SubstPred.v
   Target lemma: app_length_local
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3f248daf9956.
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
Lemma app_length_local :
  forall (X : Type) (l1 l2 : list X),
    length (app l1 l2) = length l1 + length l2.
Proof.
  intros X l1.
  induction l1 as [| a l1 IH]; intro l2.
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

End SubstPredFacts.
End CoqLoad_3f248daf9956.
