(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: unique_key_cons_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c07726f72be2.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export AuxLib.

From Coq Require Import Lists.List.

Import ListNotations.

Parameter A : Type.

Parameter B : Type.

Inductive unique_key : list (A * B) -> Prop :=
  | unique_key_nil : unique_key []
  | unique_key_cons :
      forall (a : A) (b : B) l,
      (forall b : B, ~ In (a, b) l) ->
      unique_key l -> unique_key ((a, b) :: l).

Definition key_in (a : A) (l : list (A * B)) : Prop :=
  exists b : B, In (a, b) l.

Definition disjoint_keys (l1 l2 : list (A * B)) : Prop :=
  forall a b1 b2, In (a, b1) l1 -> In (a, b2) l2 -> False.

Lemma unique_key_tail :
  forall a b l,
    unique_key ((a, b) :: l) ->
    unique_key l.
Proof.
  intros a b l H.
  inversion H; subst.
  assumption.
Qed.

Lemma unique_key_head_fresh :
  forall a b l,
    unique_key ((a, b) :: l) ->
    forall b', ~ In (a, b') l.
Proof.
  intros a b l H.
  inversion H; subst.
  assumption.
Qed.

Lemma unique_key_head_not_key_in :
  forall a b l,
    unique_key ((a, b) :: l) ->
    ~ key_in a l.
Proof.
  intros a b l H [b' Hin].
  pose proof (unique_key_head_fresh a b l H b') as Hfresh.
  apply Hfresh.
  exact Hin.
Qed.


(* Extracted target lemma. *)
Lemma unique_key_cons_iff :
  forall a b l,
    unique_key ((a, b) :: l) <-> unique_key l /\ ~ key_in a l.
Proof.
  intros a b l.
  split.
  - intro H.
    split.
    + apply unique_key_tail with (a := a) (b := b).
      exact H.
    + apply unique_key_head_not_key_in with (b := b).
      exact H.
  - intros [Huniq Hnot].
    constructor.
    + intros b' Hin.
      apply Hnot.
      exists b'.
      exact Hin.
    + exact Huniq.
Qed.

End CoqLoad_c07726f72be2.
