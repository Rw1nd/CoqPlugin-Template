(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: unique_key_app_disjoint
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5e0751a87926.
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
Lemma unique_key_app_disjoint :
  forall l1 l2,
    unique_key (l1 ++ l2) ->
    disjoint_keys l1 l2.
Proof.
  induction l1 as [| [a0 b0] t IH]; simpl; intros l2 Huniq.
  - unfold disjoint_keys.
    intros a b1 b2 Hin1 Hin2.
    inversion Hin1.
  - inversion Huniq as [| a b l Hfresh Htail]; subst.
    unfold disjoint_keys in *.
    intros a' b1 b2 Hin1 Hin2.
    simpl in Hin1.
    destruct Hin1 as [Heq | Hin1].
    + inversion Heq; subst.
      apply (Hfresh b2).
      apply in_or_app.
      right.
      exact Hin2.
    + apply (IH l2 Htail a' b1 b2 Hin1 Hin2).
Qed.

End CoqLoad_5e0751a87926.
