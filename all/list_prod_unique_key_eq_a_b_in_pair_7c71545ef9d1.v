(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: unique_key_same_key_same_value
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7c71545ef9d1.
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


(* Extracted target lemma. *)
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

End CoqLoad_7c71545ef9d1.
