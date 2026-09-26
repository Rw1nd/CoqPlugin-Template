(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: key_in_map_fst
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_05d916a4ffeb.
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
Lemma key_in_map_fst :
  forall a l,
    key_in a l <-> In a (map fst l).
Proof.
  intros a l.
  split.
  - intros [b Hin].
    change a with (fst (a, b)).
    apply in_map.
    exact Hin.
  - intro Hin.
    apply in_map_iff in Hin.
    destruct Hin as [[a' b'] [Heq Hin]].
    simpl in Heq.
    subst a'.
    exists b'.
    exact Hin.
Qed.

End CoqLoad_05d916a4ffeb.
