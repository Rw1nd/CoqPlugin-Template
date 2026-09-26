(* Source: extracted_lemmas-gpt/Huffman/Huffman_3_theories_Code.v
   Target lemma: hf_find_val_some_not_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9b04dfbeff87.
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

Lemma hf_find_val_notin_none :
  forall (A : Type) (bits : list bool) (c : @code A),
    (forall a : A, ~ In (a, bits) c) ->
    @find_val A bits c = None.
Proof.
  intros A bits c Hnot.
  induction c as [| [a0 bits0] c IH].
  - reflexivity.
  - simpl.
    destruct (list_eq_dec Bool.bool_dec bits bits0) as [Heq | Hneq].
    + subst bits0.
      exfalso.
      apply (Hnot a0).
      simpl.
      left.
      reflexivity.
    + apply IH.
      intros a HIn.
      apply (Hnot a).
      simpl.
      right.
      exact HIn.
Qed.

Lemma hf_not_null_find_val_nil :
  forall (A : Type) (c : @code A),
    @not_null A c ->
    @find_val A [] c = None.
Proof.
  intros A c Hnn.
  apply (@hf_find_val_notin_none A [] c).
  intro a.
  apply Hnn.
Qed.


(* Extracted target lemma. *)
Lemma hf_find_val_some_not_nil :
  forall (A : Type) (c : @code A) (bits : list bool) (a : A),
    @not_null A c ->
    @find_val A bits c = Some a ->
    bits <> [].
Proof.
  intros A c bits a Hnn Hsome Heq.
  subst bits.
  rewrite (@hf_not_null_find_val_nil A c Hnn) in Hsome.
  discriminate Hsome.
Qed.

End CoqLoad_9b04dfbeff87.
