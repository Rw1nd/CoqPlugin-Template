(* Source: extracted_lemmas-gpt/Huffman/Huffman_10_theories_Frequency.v
   Target lemma: positive_counts_frequency_list
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8edb17a82397.
From Coq Require Import List Sorting.Permutation.

From Huffman Require Import AuxLib UniqueKey.

From Coq Require Import Lia.

Import ListNotations.

Section FrequencyLists.

Variable A : Type.

Variable A_eq_dec : forall x y : A, {x = y} + {x <> y}.

Fixpoint id_list (a : A) (n : nat) {struct n} : list A :=
  match n with
  | O => []
  | S n1 => a :: id_list a n1
  end.

Fixpoint add_frequency_list (a : A) (l : list (A * nat)) {struct l} :
  list (A * nat) :=
  match l with
  | [] => (a, 1) :: []
  | (b, n) :: l1 =>
      match A_eq_dec a b with
      | left _ => (a, S n) :: l1
      | right _ => (b, n) :: add_frequency_list a l1
      end
  end.

Fixpoint frequency_list (l : list A) : list (A * nat) :=
  match l with
  | [] => []
  | a :: l1 => add_frequency_list a (frequency_list l1)
  end.

Fixpoint number_of_occurrences (a : A) (l : list A) {struct l} : nat :=
  match l with
  | [] => 0
  | b :: l1 =>
      match A_eq_dec a b with
      | left _ => S (number_of_occurrences a l1)
      | right _ => number_of_occurrences a l1
      end
  end.

Fixpoint freq_keys (l : list (A * nat)) : list A :=
  match l with
  | [] => []
  | (a, _) :: l1 => a :: freq_keys l1
  end.

Fixpoint lookup_frequency (a : A) (l : list (A * nat)) : nat :=
  match l with
  | [] => 0
  | (b, n) :: l1 =>
      match A_eq_dec a b with
      | left _ => n
      | right _ => lookup_frequency a l1
      end
  end.

Fixpoint sum_counts (l : list (A * nat)) : nat :=
  match l with
  | [] => 0
  | (_, n) :: l1 => n + sum_counts l1
  end.

Definition positive_counts (l : list (A * nat)) : Prop :=
  forall x n, In (x, n) l -> 0 < n.

Lemma positive_counts_add_frequency_list :
  forall a l,
    positive_counts l ->
    positive_counts (add_frequency_list a l).
Proof.
  intros a l Hpos.
  induction l as [| [b m] l IH]; simpl.
  - intros x n Hin.
    destruct Hin as [Hin | Hin].
    + inversion Hin; subst. lia.
    + contradiction.
  - destruct (A_eq_dec a b) as [Heq | Hneq].
    + intros x n Hin.
      destruct Hin as [Hin | Hin].
      * inversion Hin; subst. lia.
      * apply Hpos with (x := x) (n := n). right. exact Hin.
    + intros x n Hin.
      destruct Hin as [Hin | Hin].
      * inversion Hin; subst.
        apply Hpos with (x := x) (n := n). left. reflexivity.
      * assert (positive_counts l) as Hpl.
        { intros y k Hy.
          apply Hpos with (x := y) (n := k). right. exact Hy. }
        exact (IH Hpl x n Hin).
Qed.


(* Extracted target lemma. *)
Theorem positive_counts_frequency_list :
  forall l,
    positive_counts (frequency_list l).
Proof.
  induction l as [| a l IH]; simpl.
  - intros x n Hin. contradiction.
  - apply positive_counts_add_frequency_list.
    exact IH.
Qed.

End FrequencyLists.
End CoqLoad_8edb17a82397.
