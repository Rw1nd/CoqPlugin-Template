(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: unique_key_filter
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8ecaf2da4359.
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
Lemma unique_key_filter :
  forall (p : A * B -> bool) l,
    unique_key l ->
    unique_key (filter p l).
Proof.
  intros p l Huniq.
  induction Huniq as [| a b l Hfresh Huniq IH]; simpl.
  - constructor.
  - destruct (p (a, b)) eqn:Hp.
    + constructor.
      * intros b' Hin.
        apply filter_In in Hin.
        destruct Hin as [Hin _].
        apply (Hfresh b').
        exact Hin.
      * exact IH.
    + exact IH.
Qed.

End CoqLoad_8ecaf2da4359.
