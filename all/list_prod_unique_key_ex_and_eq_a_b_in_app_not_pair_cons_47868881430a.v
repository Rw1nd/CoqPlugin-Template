(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: unique_key_in_split
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_47868881430a.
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
Lemma unique_key_in_split :
  forall l a b,
    unique_key l ->
    In (a, b) l ->
    exists l1 l2,
      l = l1 ++ (a, b) :: l2 /\
      (forall b', ~ In (a, b') l1) /\
      (forall b', ~ In (a, b') l2).
Proof.
  intros l a b Huniq Hin.
  induction Huniq as [| a0 b0 l Hfresh Huniq IH].
  - inversion Hin.
  - simpl in Hin.
    destruct Hin as [Heq | Hin].
    + inversion Heq; subst.
      exists [], l.
      split.
      * reflexivity.
      * split.
        -- intros b' HIn.
           inversion HIn.
        -- exact Hfresh.
    + destruct (IH Hin) as [l1 [l2 [Heq [Hnot1 Hnot2]]]].
      exists ((a0, b0) :: l1), l2.
      split.
      * simpl.
        rewrite Heq.
        reflexivity.
      * split.
        -- intros b' HIn.
           simpl in HIn.
           destruct HIn as [Heq' | HIn].
           ++ inversion Heq'; subst.
              apply (Hfresh b).
              exact Hin.
           ++ apply (Hnot1 b').
              exact HIn.
        -- exact Hnot2.
Qed.

End CoqLoad_47868881430a.
