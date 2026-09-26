(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: unique_key_app_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_19b8cd9aa8cf.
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

Lemma unique_key_app_inv_r :
  forall l1 l2,
    unique_key (l1 ++ l2) ->
    unique_key l2.
Proof.
  induction l1 as [| [a b] t IH]; simpl; intros l2 H.
  - exact H.
  - inversion H as [| a0 b0 l Hfresh Htail]; subst.
    apply IH.
    exact Htail.
Qed.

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


(* Extracted target lemma. *)
Theorem unique_key_app_iff :
  forall l1 l2,
    unique_key (l1 ++ l2) <->
    unique_key l1 /\ unique_key l2 /\ disjoint_keys l1 l2.
Proof.
  intros l1 l2.
  split.
  - intro H.
    split.
    + apply unique_key_app_inv_l with (l2 := l2).
      exact H.
    + split.
      * apply unique_key_app_inv_r with (l1 := l1).
        exact H.
      * apply unique_key_app_disjoint with (l2 := l2).
        exact H.
  - intros [H1 [H2 Hdisj]].
    apply unique_key_app_intro; assumption.
Qed.

End CoqLoad_19b8cd9aa8cf.
