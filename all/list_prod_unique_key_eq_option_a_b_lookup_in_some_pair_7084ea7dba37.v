(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: lookup_value_unique
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7084ea7dba37.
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

Lemma unique_key_same_key_same_value :
  forall l a b1 b2,
    unique_key l ->
    In (a, b1) l ->
    In (a, b2) l ->
    b1 = b2.
Proof.
  intros l a b1 b2 Huniq.
  induction Huniq as [| a0 b0 l Hfresh Huniq IH]; intros Hin1 Hin2.
  - inversion Hin1.
  - simpl in Hin1, Hin2.
    destruct Hin1 as [Heq1 | Hin1];
    destruct Hin2 as [Heq2 | Hin2].
    + inversion Heq1; inversion Heq2; subst; reflexivity.
    + inversion Heq1; subst.
      exfalso.
      apply (Hfresh b2).
      exact Hin2.
    + inversion Heq2; subst.
      exfalso.
      apply (Hfresh b1).
      exact Hin1.
    + apply IH; assumption.
Qed.

Parameter eq_dec : forall x y : A, {x = y} + {x <> y}.

Fixpoint lookup (a : A) (l : list (A * B)) : option B :=
  match l with
  | [] => None
  | (a', b) :: t => if eq_dec a a' then Some b else lookup a t
  end.

Fixpoint remove_key (a : A) (l : list (A * B)) : list (A * B) :=
  match l with
  | [] => []
  | (a', b) :: t =>
      if eq_dec a a' then remove_key a t else (a', b) :: remove_key a t
  end.

Definition update (a : A) (b : B) (l : list (A * B)) : list (A * B) :=
  (a, b) :: remove_key a l.

Lemma lookup_sound :
  forall a l b,
    lookup a l = Some b ->
    In (a, b) l.
Proof.
  intros a l.
  induction l as [| [k v] t IH]; simpl; intros b H.
  - discriminate H.
  - destruct (eq_dec a k) as [E | E].
    + subst k.
      inversion H; subst.
      left.
      reflexivity.
    + right.
      apply IH.
      exact H.
Qed.


(* Extracted target lemma. *)
Lemma lookup_value_unique :
  forall a b1 b2 l,
    unique_key l ->
    lookup a l = Some b1 ->
    In (a, b2) l ->
    b1 = b2.
Proof.
  intros a b1 b2 l Huniq Hlook Hin.
  apply (unique_key_same_key_same_value l a b1 b2 Huniq).
  - apply lookup_sound.
    exact Hlook.
  - exact Hin.
Qed.

End CoqLoad_7084ea7dba37.
