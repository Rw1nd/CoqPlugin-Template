(* Source: extracted_lemmas-gpt/Huffman/Huffman_20_theories_HeightPred.v
   Target lemma: height_pred_user_tree_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e395969d8c11.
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

Lemma height_pred_user_length_eq :
  forall (A : Type) (n : nat) (ln : list nat) (l : list (btree A)) (t : btree A),
    height_pred n ln l t ->
    length ln = length l.
Proof.
  intros A n ln l t H.
  induction H as [n t|n ln1 ln2 t1 t2 l1 l2 H1 IH1 H2 IH2]; simpl.
  - reflexivity.
  - rewrite app_length, app_length, IH1, IH2.
    reflexivity.
Qed.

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

Lemma height_pred_user_tree_list_length_1 :
  forall (A : Type) (n : nat) (ln : list nat) (l : list (btree A)) (t : btree A),
    height_pred n ln l t ->
    length l = 1 ->
    ln = [n] /\ l = [t].
Proof.
  intros A n ln l t H Hlen.
  eapply height_pred_user_length_1; eauto.
  rewrite (height_pred_user_length_eq A n ln l t H).
  exact Hlen.
Qed.


(* Extracted target lemma. *)
Lemma height_pred_user_tree_singleton :
  forall (A : Type) (n : nat) (ln : list nat) (u : btree A) (t : btree A),
    height_pred n ln [u] t ->
    ln = [n] /\ u = t.
Proof.
  intros A n ln u t H.
  pose proof (height_pred_user_tree_list_length_1 A n ln [u] t H eq_refl) as [Hln Hl].
  inversion Hl; subst.
  split; auto.
Qed.

End CoqLoad_e395969d8c11.
