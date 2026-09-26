(* Source: extracted_lemmas-gpt/Huffman/Huffman_10_theories_Frequency.v
   Target lemma: frequency_list_nodup_input_counts_le_1
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8b8d8cf4d58d.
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

Lemma number_of_occurrences_not_in_zero :
  forall x l,
    ~ In x l ->
    number_of_occurrences x l = 0.
Proof.
  intros x l.
  induction l as [| a l IH]; simpl; intros Hnotin.
  - reflexivity.
  - destruct (A_eq_dec x a) as [Heq | Hneq].
    + subst. exfalso. apply Hnotin. left. reflexivity.
    + apply IH. intro Hin. apply Hnotin. right. exact Hin.
Qed.

Lemma number_of_occurrences_nodup_le_1 :
  forall x l,
    NoDup l ->
    number_of_occurrences x l <= 1.
Proof.
  intros x l Hnodup.
  induction Hnodup as [| a l Hnotin Hnodup IH]; simpl.
  - lia.
  - destruct (A_eq_dec x a) as [Heq | Hneq].
    + subst.
      destruct (A_eq_dec a a).
      * rewrite number_of_occurrences_not_in_zero by exact Hnotin. lia.
      * contradiction.
    + destruct (A_eq_dec x a).
      * contradiction.
      * exact IH.
Qed.

Lemma lookup_add_frequency_list_eq :
  forall a l,
    lookup_frequency a (add_frequency_list a l) = S (lookup_frequency a l).
Proof.
  intros a l.
  induction l as [| [b n] l IH]; simpl.
  - destruct (A_eq_dec a a).
    + reflexivity.
    + contradiction.
  - destruct (A_eq_dec a b) as [Heq | Hneq].
    + subst b. simpl.
      destruct (A_eq_dec a a).
      * reflexivity.
      * contradiction.
    + simpl.
      destruct (A_eq_dec a b).
      * contradiction.
      * exact IH.
Qed.

Lemma lookup_add_frequency_list_neq :
  forall x a l,
    x <> a ->
    lookup_frequency x (add_frequency_list a l) = lookup_frequency x l.
Proof.
  intros x a l Hneq.
  induction l as [| [b n] l IH]; simpl.
  - destruct (A_eq_dec x a).
    + contradiction.
    + reflexivity.
  - destruct (A_eq_dec a b) as [Heq | Hneqab].
    + subst b. simpl.
      destruct (A_eq_dec x a).
      * contradiction.
      * reflexivity.
    + destruct (A_eq_dec x b) as [Heqxb | Hneqxb].
      * subst b. simpl.
        destruct (A_eq_dec x x).
        -- reflexivity.
        -- contradiction.
      * simpl.
        destruct (A_eq_dec x b).
        -- contradiction.
        -- exact IH.
Qed.

Theorem lookup_frequency_list :
  forall x l,
    lookup_frequency x (frequency_list l) = number_of_occurrences x l.
Proof.
  intros x l.
  induction l as [| a l IH]; simpl.
  - reflexivity.
  - destruct (A_eq_dec x a) as [Heq | Hneq].
    + subst. rewrite lookup_add_frequency_list_eq, IH. simpl.
      destruct (A_eq_dec a a).
      * reflexivity.
      * contradiction.
    + rewrite lookup_add_frequency_list_neq by exact Hneq.
      rewrite IH. simpl.
      destruct (A_eq_dec x a).
      * contradiction.
      * reflexivity.
Qed.


(* Extracted target lemma. *)
Theorem frequency_list_nodup_input_counts_le_1 :
  forall x l,
    NoDup l ->
    lookup_frequency x (frequency_list l) <= 1.
Proof.
  intros x l Hnd.
  rewrite lookup_frequency_list.
  apply number_of_occurrences_nodup_le_1.
  exact Hnd.
Qed.

End FrequencyLists.
End CoqLoad_8b8d8cf4d58d.
