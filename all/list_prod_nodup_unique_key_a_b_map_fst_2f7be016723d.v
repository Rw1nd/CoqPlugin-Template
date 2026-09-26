(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: NoDup_fst_unique_key
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2f7be016723d.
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
Lemma NoDup_fst_unique_key :
  forall l,
    NoDup (map fst l) ->
    unique_key l.
Proof.
  induction l as [| [a b] l IH]; intro H.
  - constructor.
  - simpl in H.
    inversion H as [| x xs Hnot Hnodup]; subst.
    constructor.
    + intros b' Hin.
      apply Hnot.
      change a with (fst (a, b')).
      apply in_map.
      exact Hin.
    + apply IH.
      exact Hnodup.
Qed.

End CoqLoad_2f7be016723d.
