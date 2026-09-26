(* Source: extracted_lemmas-gpt/Huffman/Huffman_3_theories_Code.v
   Target lemma: hf_find_val_in_unique_prefix
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fdd51c9e04f9.
From Coq Require Bool.

From Coq Require Import Sorting.Permutation.

From Huffman Require Export AuxLib UniqueKey Frequency.

From Coq Require Import Lists.List.

Import ListNotations.

Inductive is_prefix : list bool -> list bool -> Prop :=
  | is_prefix_nil : forall l, is_prefix [] l
  | is_prefix_cons : forall b l1 l2,
      is_prefix l1 l2 -> is_prefix (b :: l1) (b :: l2).

Definition code (A : Type) : Type := list (A * list bool).

Fixpoint find_val (A : Type) (bits : list bool) (c : code A) : option A :=
  match c with
  | [] => None
  | (a, bits') :: c' =>
      match list_eq_dec Bool.bool_dec bits bits' with
      | left _ => Some a
      | right _ => find_val A bits c'
      end
  end.

Definition unique_prefix (A : Type) (c : code A) : Prop :=
  (forall (a1 a2 : A) (bits1 bits2 : list bool),
      In (a1, bits1) c -> In (a2, bits2) c ->
      is_prefix bits1 bits2 -> a1 = a2) /\
  unique_key c.

Definition not_null (A : Type) (c : code A) : Prop :=
  forall a : A, ~ In (a, []) c.

Lemma hf_is_prefix_refl :
  forall l : list bool, is_prefix l l.
Proof.
  induction l as [| b l IH].
  - constructor.
  - constructor. exact IH.
Qed.

Lemma hf_unique_prefix_prefix_eq :
  forall (A : Type) (c : @code A) (a1 a2 : A)
         (bits1 bits2 : list bool),
    @unique_prefix A c ->
    In (a1, bits1) c ->
    In (a2, bits2) c ->
    is_prefix bits1 bits2 ->
    a1 = a2.
Proof.
  intros A c a1 a2 bits1 bits2 Hup H1 H2 Hpref.
  destruct Hup as [Hprefu _].
  eapply Hprefu; eauto.
Qed.

Lemma hf_unique_prefix_same_bits :
  forall (A : Type) (c : @code A) (a1 a2 : A) (bits : list bool),
    @unique_prefix A c ->
    In (a1, bits) c ->
    In (a2, bits) c ->
    a1 = a2.
Proof.
  intros A c a1 a2 bits Hup H1 H2.
  apply (hf_unique_prefix_prefix_eq A c a1 a2 bits bits Hup H1 H2).
  apply hf_is_prefix_refl.
Qed.

Lemma hf_find_val_some_in :
  forall (A : Type) (bits : list bool) (c : @code A) (a : A),
    @find_val A bits c = Some a ->
    In (a, bits) c.
Proof.
  intros A bits c.
  induction c as [| [a0 bits0] c IH]; intros a H.
  - simpl in H. discriminate H.
  - simpl in H.
    destruct (list_eq_dec Bool.bool_dec bits bits0) as [Heq | Hneq].
    + subst bits0.
      inversion H; subst.
      simpl.
      left.
      reflexivity.
    + simpl.
      right.
      apply IH.
      exact H.
Qed.

Lemma hf_find_val_in_some :
  forall (A : Type) (bits : list bool) (c : @code A) (a : A),
    In (a, bits) c ->
    exists a', @find_val A bits c = Some a'.
Proof.
  intros A bits c.
  induction c as [| [a0 bits0] c IH]; intros a HIn.
  - inversion HIn.
  - simpl in HIn.
    destruct HIn as [HIn | HIn].
    + inversion HIn; subst.
      simpl.
      destruct (list_eq_dec Bool.bool_dec bits bits) as [H | H].
      * exists a. reflexivity.
      * contradiction.
    + simpl.
      destruct (list_eq_dec Bool.bool_dec bits bits0) as [Heq | Hneq].
      * exists a0. reflexivity.
      * apply (IH a). exact HIn.
Qed.


(* Extracted target lemma. *)
Lemma hf_find_val_in_unique_prefix :
  forall (A : Type) (bits : list bool) (c : @code A) (a : A),
    In (a, bits) c ->
    @unique_prefix A c ->
    @find_val A bits c = Some a.
Proof.
  intros A bits c a HIn Hup.
  destruct (@hf_find_val_in_some A bits c a HIn) as [a' Hsome].
  pose proof (@hf_find_val_some_in A bits c a' Hsome) as Hin'.
  pose proof (@hf_unique_prefix_same_bits A c a a' bits Hup HIn Hin') as Heq.
  symmetry in Heq.
  subst a'.
  exact Hsome.
Qed.

End CoqLoad_fdd51c9e04f9.
