(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: unique_key_app_inv_l
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_59da28091a41.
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
Lemma unique_key_app_inv_l :
  forall l1 l2,
    unique_key (l1 ++ l2) ->
    unique_key l1.
Proof.
  induction l1 as [| [a b] t IH]; simpl; intros l2 H.
  - constructor.
  - inversion H as [| a0 b0 l Hfresh Htail]; subst.
    constructor.
    + intros b' Hin.
      apply (Hfresh b').
      apply in_or_app.
      left.
      exact Hin.
    + apply (IH l2).
      exact Htail.
Qed.

End CoqLoad_59da28091a41.
