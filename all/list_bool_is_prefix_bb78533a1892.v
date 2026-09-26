(* Source: extracted_lemmas-gpt/Huffman/Huffman_3_theories_Code.v
   Target lemma: hf_is_prefix_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bb78533a1892.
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
Lemma hf_is_prefix_trans :
  forall l1 l2 l3 : list bool,
    is_prefix l1 l2 -> is_prefix l2 l3 -> is_prefix l1 l3.
Proof.
  intros l1 l2 l3 H12 H23.
  revert l1 H12.
  induction H23 as [l3 | bit l2 l3 H23 IH]; intros l1 H12.
  - inversion H12. constructor.
  - inversion H12 as [| bit' l1' l2' H12']; subst.
    + constructor.
    + constructor. apply IH. exact H12'.
Qed.

End CoqLoad_bb78533a1892.
