(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: Permutation_map_fst
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6bf2b3b187bd.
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
Lemma Permutation_map_fst :
  forall l l' : list (A * B),
    Permutation l l' ->
    Permutation (map fst l) (map fst l').
Proof.
  intros l l' Hperm.
  induction Hperm; simpl.
  - constructor.
  - constructor.
    exact IHHperm.
  - apply perm_swap.
  - eapply Permutation_trans.
    + exact IHHperm1.
    + exact IHHperm2.
Qed.

End CoqLoad_6bf2b3b187bd.
