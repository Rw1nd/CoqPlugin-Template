(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: unique_key_app_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7c209affff77.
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
Lemma unique_key_app_intro :
  forall l1 l2,
    unique_key l1 ->
    unique_key l2 ->
    disjoint_keys l1 l2 ->
    unique_key (l1 ++ l2).
Proof.
  intros l1 l2 Huniq1 Huniq2 Hdisj.
  induction Huniq1 as [| a b l Hfresh Huniq IH].
  - simpl. exact Huniq2.
  - simpl. constructor.
    + intros b' Hin.
      apply in_app_or in Hin.
      destruct Hin as [HinL | HinR].
      * apply (Hfresh b'). exact HinL.
      * unfold disjoint_keys in Hdisj.
        apply (Hdisj a b b').
        left. reflexivity.
        exact HinR.
    + (* Use the induction hypothesis on the tail; disjointness for l2
         follows from disjointness between (a,b)::l and l2. *)
      assert (disjoint_keys l l2) as Hdisj_tail.
      {
        unfold disjoint_keys.
        intros a' b1 b2 Hin1 Hin2.
        apply (Hdisj a' b1 b2).
        right. exact Hin1.
        exact Hin2.
      }
      apply IH.
      exact Hdisj_tail.
Qed.

End CoqLoad_7c209affff77.
