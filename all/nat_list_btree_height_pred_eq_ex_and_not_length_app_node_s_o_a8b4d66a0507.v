(* Source: extracted_lemmas-gpt/Huffman/Huffman_20_theories_HeightPred.v
   Target lemma: height_pred_user_node_length_ne_1_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a8b4d66a0507.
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

Lemma height_pred_user_node_inv :
  forall (A : Type) (n : nat) (ln : list nat) (l : list (btree A))
         (t1 t2 : btree A),
    height_pred n ln l (node t1 t2) ->
    (ln = [n] /\ l = [node t1 t2]) \/
    exists ln1 ln2 l1 l2,
      height_pred (S n) ln1 l1 t1 /\
      height_pred (S n) ln2 l2 t2 /\
      ln = ln1 ++ ln2 /\ l = l1 ++ l2.
Proof.
  intros A n ln l t1 t2 H.
  inversion H; subst.
  - left. split; reflexivity.
  - right.
    do 4 eexists.
    repeat split; eauto.
Qed.

Lemma height_pred_user_node_nontrivial_inv :
  forall (A : Type) (n : nat) (ln : list nat) (l : list (btree A))
         (t1 t2 : btree A),
    height_pred n ln l (node t1 t2) ->
    ln <> [n] ->
    exists ln1 ln2 l1 l2,
      height_pred (S n) ln1 l1 t1 /\
      height_pred (S n) ln2 l2 t2 /\
      ln = ln1 ++ ln2 /\ l = l1 ++ l2.
Proof.
  intros A n ln l t1 t2 H Hneq.
  destruct (height_pred_user_node_inv A n ln l t1 t2 H) as [[Hln Hl]|Hex].
  - exfalso. apply Hneq. exact Hln.
  - exact Hex.
Qed.


(* Extracted target lemma. *)
Lemma height_pred_user_node_length_ne_1_inv :
  forall (A : Type) (n : nat) (ln : list nat) (l : list (btree A))
         (t1 t2 : btree A),
    height_pred n ln l (node t1 t2) ->
    length ln <> 1 ->
    exists ln1 ln2 l1 l2,
      height_pred (S n) ln1 l1 t1 /\
      height_pred (S n) ln2 l2 t2 /\
      ln = ln1 ++ ln2 /\ l = l1 ++ l2.
Proof.
  intros A n ln l t1 t2 H Hneq.
  eapply height_pred_user_node_nontrivial_inv; eauto.
  intro Hln.
  apply Hneq.
  subst.
  reflexivity.
Qed.

End CoqLoad_a8b4d66a0507.
