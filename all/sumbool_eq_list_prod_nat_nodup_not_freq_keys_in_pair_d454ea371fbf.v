(* Source: extracted_lemmas-gpt/Huffman/Huffman_10_theories_Frequency.v
   Target lemma: pair_unique_of_nodup_freq_keys
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d454ea371fbf.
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

Lemma in_pair_freq_keys :
  forall x n l, In (x, n) l -> In x (freq_keys l).
Proof.
  intros x n l.
  induction l as [| [a m] l IH]; simpl; intros Hin.
  - contradiction.
  - destruct Hin as [Hin | Hin].
    + inversion Hin; subst. left. reflexivity.
    + right. apply IH. exact Hin.
Qed.

Lemma lookup_frequency_in :
  forall l x n,
    NoDup (freq_keys l) ->
    In (x, n) l ->
    lookup_frequency x l = n.
Proof.
  intros l x n Hnd Hin.
  induction l as [| [a m] l IH]; simpl in *.
  - contradiction.
  - inversion Hnd as [| k ks Hnotin Hnd']; subst.
    destruct Hin as [Hin | Hin].
    + inversion Hin; subst.
      destruct (A_eq_dec x x).
      * reflexivity.
      * contradiction.
    + assert (x <> a) as Hneq.
      { intro Heq. subst.
        apply Hnotin.
        apply in_pair_freq_keys with (n := n).
        exact Hin. }
      destruct (A_eq_dec x a).
      * contradiction.
      * apply IH; assumption.
Qed.


(* Extracted target lemma. *)
Lemma pair_unique_of_nodup_freq_keys :
  forall l x n m,
    NoDup (freq_keys l) ->
    In (x, n) l ->
    In (x, m) l ->
    n = m.
Proof.
  intros l x n m Hnd Hin Hm.
  pose proof (lookup_frequency_in l x n Hnd Hin) as H1.
  pose proof (lookup_frequency_in l x m Hnd Hm) as H2.
  congruence.
Qed.

End FrequencyLists.
End CoqLoad_d454ea371fbf.
