(* Source: extracted_lemmas-gpt/Huffman/Huffman_20_theories_HeightPred.v
   Target lemma: height_pred_user_nontrivial_lengths_ge_2
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_79baa8368f04.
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

Lemma height_pred_user_lengths_pos :
  forall (A : Type) (n : nat) (ln : list nat) (l : list (btree A)) (t : btree A),
    height_pred n ln l t ->
    0 < length ln /\ 0 < length l.
Proof.
  intros A n ln l t H.
  induction H as [n t|n ln1 ln2 t1 t2 l1 l2 H1 IH1 H2 IH2]; simpl.
  - split; lia.
  - destruct IH1 as [IHln1 IHl1].
    destruct IH2 as [IHln2 IHl2].
    rewrite app_length, app_length.
    split; lia.
Qed.


(* Extracted target lemma. *)
Lemma height_pred_user_nontrivial_lengths_ge_2 :
  forall (A : Type) (n : nat) (ln : list nat) (l : list (btree A)) (t : btree A),
    height_pred n ln l t ->
    ln <> [n] ->
    2 <= length ln /\ 2 <= length l.
Proof.
  intros A n ln l t H.
  induction H as [n t|n ln1 ln2 t1 t2 l1 l2 H1 IH1 H2 IH2]; simpl; intros Hneq.
  - exfalso. apply Hneq. reflexivity.
  - destruct (height_pred_user_lengths_pos A (S n) ln1 l1 t1 H1) as [Hln1 Hl1].
    destruct (height_pred_user_lengths_pos A (S n) ln2 l2 t2 H2) as [Hln2 Hl2].
    rewrite app_length, app_length.
    split; lia.
Qed.

End CoqLoad_79baa8368f04.
