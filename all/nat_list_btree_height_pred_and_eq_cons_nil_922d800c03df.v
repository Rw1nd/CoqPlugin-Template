(* Source: extracted_lemmas-gpt/Huffman/Huffman_20_theories_HeightPred.v
   Target lemma: height_pred_user_singleton_value
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_922d800c03df.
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

Lemma height_pred_user_length_1 :
  forall (A : Type) (n : nat) (ln : list nat) (l : list (btree A)) (t : btree A),
    height_pred n ln l t ->
    length ln = 1 ->
    ln = [n] /\ l = [t].
Proof.
  intros A n ln l t H.
  induction H as [n t|n ln1 ln2 t1 t2 l1 l2 H1 IH1 H2 IH2]; simpl; intros Hlen.
  - inversion Hlen.
    split; reflexivity.
  - exfalso.
    rewrite app_length in Hlen.
    destruct (height_pred_user_lengths_pos A (S n) ln1 l1 t1 H1) as [Hlen1 _].
    destruct (height_pred_user_lengths_pos A (S n) ln2 l2 t2 H2) as [Hlen2 _].
    lia.
Qed.


(* Extracted target lemma. *)
Lemma height_pred_user_singleton_value :
  forall (A : Type) (n m : nat) (l : list (btree A)) (t : btree A),
    height_pred n [m] l t ->
    m = n /\ l = [t].
Proof.
  intros A n m l t H.
  pose proof (height_pred_user_length_1 A n [m] l t H eq_refl) as [Hmn Hl].
  inversion Hmn; subst.
  split; auto.
Qed.

End CoqLoad_922d800c03df.
