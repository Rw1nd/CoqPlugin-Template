(* Source: extracted_lemmas-gpt/Huffman/Huffman_20_theories_HeightPred.v
   Target lemma: height_pred_user_in_root_depth_lengths_1
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_676d7c7a9209.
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

Lemma height_pred_user_depth_ge :
  forall (A : Type) (n : nat) (ln : list nat) (l : list (btree A))
         (t : btree A) (m : nat),
    height_pred n ln l t ->
    In m ln ->
    n <= m.
Proof.
  intros A n ln l t m H.
  induction H as [n t|n ln1 ln2 t1 t2 l1 l2 H1 IH1 H2 IH2]; simpl; intros Hin.
  - destruct Hin as [Hin|Hin].
    + subst; lia.
    + contradiction.
  - apply in_app_or in Hin.
    destruct Hin as [Hin|Hin].
    + specialize (IH1 Hin). lia.
    + specialize (IH2 Hin). lia.
Qed.

Lemma height_pred_user_in_root_depth :
  forall (A : Type) (n : nat) (ln : list nat) (l : list (btree A)) (t : btree A),
    height_pred n ln l t ->
    In n ln ->
    ln = [n] /\ l = [t].
Proof.
  intros A n ln l t H.
  induction H as [n t|n ln1 ln2 t1 t2 l1 l2 H1 IH1 H2 IH2]; simpl; intros Hin.
  - destruct Hin as [Hin|Hin].
    + subst. split; reflexivity.
    + contradiction.
  - apply in_app_or in Hin.
    destruct Hin as [Hin|Hin].
    + exfalso.
      pose proof (height_pred_user_depth_ge A (S n) ln1 l1 t1 n H1 Hin) as Hge.
      lia.
    + exfalso.
      pose proof (height_pred_user_depth_ge A (S n) ln2 l2 t2 n H2 Hin) as Hge.
      lia.
Qed.


(* Extracted target lemma. *)
Lemma height_pred_user_in_root_depth_lengths_1 :
  forall (A : Type) (n : nat) (ln : list nat) (l : list (btree A)) (t : btree A),
    height_pred n ln l t ->
    In n ln ->
    length ln = 1 /\ length l = 1.
Proof.
  intros A n ln l t H Hin.
  pose proof (height_pred_user_in_root_depth A n ln l t H Hin) as Hin'.
  destruct Hin' as [Hln Hl].
  subst.
  simpl.
  auto.
Qed.

End CoqLoad_676d7c7a9209.
