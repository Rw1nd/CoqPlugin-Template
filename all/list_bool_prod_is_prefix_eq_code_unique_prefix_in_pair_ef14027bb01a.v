(* Source: extracted_lemmas-gpt/Huffman/Huffman_3_theories_Code.v
   Target lemma: hf_unique_prefix_prefix_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ef14027bb01a.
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


(* Extracted target lemma. *)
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

End CoqLoad_ef14027bb01a.
