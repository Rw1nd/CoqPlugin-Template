(* Source: extracted_lemmas-gpt/Huffman/Huffman_20_theories_HeightPred.v
   Target lemma: height_pred_user_compose
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_09090e4df858.
From Coq Require Import ArithRing.

From Huffman Require Export AuxLib OrderedCover WeightTree Ordered Prod2List.

From Coq Require Import List Lia.

Import ListNotations.

Inductive height_pred {A : Type} :
  nat -> list nat -> list (btree A) -> btree A -> Prop :=
| height_pred_nil :
    forall (n : nat) (t : btree A),
      height_pred n [n] [t] t
| height_pred_node :
    forall
      (n : nat) (ln1 ln2 : list nat) (t1 t2 : btree A)
      (l1 l2 : list (btree A)),
      height_pred (S n) ln1 l1 t1 ->
      height_pred (S n) ln2 l2 t2 ->
      height_pred n (ln1 ++ ln2) (l1 ++ l2) (node t1 t2).


(* Extracted target lemma. *)
Lemma height_pred_user_compose :
  forall (A : Type) (n : nat)
         (ln1 ln2 : list nat) (l1 l2 : list (btree A)) (t1 t2 : btree A),
    height_pred (S n) ln1 l1 t1 ->
    height_pred (S n) ln2 l2 t2 ->
    height_pred n (ln1 ++ ln2) (l1 ++ l2) (node t1 t2).
Proof.
  intros A n ln1 ln2 l1 l2 t1 t2 H1 H2.
  constructor; assumption.
Qed.

End CoqLoad_09090e4df858.
