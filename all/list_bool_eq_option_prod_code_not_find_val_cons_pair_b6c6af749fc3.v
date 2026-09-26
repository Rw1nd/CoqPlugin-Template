(* Source: extracted_lemmas-gpt/Huffman/Huffman_3_theories_Code.v
   Target lemma: hf_find_val_tail
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b6c6af749fc3.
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
Lemma hf_find_val_tail :
  forall (A : Type) (a : A) (bits bits' : list bool) (c : @code A),
    bits <> bits' ->
    @find_val A bits ((a, bits') :: c) = @find_val A bits c.
Proof.
  intros A a bits bits' c Hneq.
  simpl.
  destruct (list_eq_dec Bool.bool_dec bits bits') as [Heq | Heq].
  - contradiction.
  - reflexivity.
Qed.

End CoqLoad_b6c6af749fc3.
