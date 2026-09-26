(* Source: extracted_lemmas-gpt/Huffman/Huffman_10_theories_Frequency.v
   Target lemma: frequency_list_complete
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_068b832b84c6.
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

Lemma in_freq_keys_exists_pair :
  forall x l, In x (freq_keys l) -> exists n, In (x, n) l.
Proof.
  intros x l.
  induction l as [| [a n] l IH]; simpl; intros Hin.
  - contradiction.
  - destruct Hin as [Hin | Hin].
    + subst. exists n. left. reflexivity.
    + destruct (IH Hin) as [m Hm].
      exists m. right. exact Hm.
Qed.

Lemma in_freq_keys_add_frequency_list_iff :
  forall x a l,
    In x (freq_keys (add_frequency_list a l)) <-> x = a \/ In x (freq_keys l).
Proof.
  intros x a l.
  induction l as [| [b n] l IH]; simpl.
  - split; intros Hin.
    + simpl in Hin. destruct Hin as [Hax | HinNil].
      * left. symmetry. exact Hax.
      * right. exact HinNil.
    + destruct Hin as [HxEq | HinNil].
      * subst. simpl. left. reflexivity.
      * contradiction.
  - destruct (A_eq_dec a b) as [Heq | Hneq].
    + subst b. split; intros Hin.
      * right. exact Hin.
      * destruct Hin as [HxEq | Hin']; subst.
        -- simpl. left. reflexivity.
        -- exact Hin'.
    + split; intros Hin.
      * (* -> direction *)
        simpl in Hin. destruct Hin as [HbEqX | HinTail].
        -- right. simpl. left. exact HbEqX.
        -- destruct (proj1 IH HinTail) as [HxEq | HinKeysL].
           ++ left. exact HxEq.
           ++ right. simpl. right. exact HinKeysL.
      * (* <- direction *)
        destruct Hin as [HxEq | HinKeysBig].
        -- subst. simpl. right.
           apply (proj2 IH). left. reflexivity.
        -- simpl in HinKeysBig. destruct HinKeysBig as [HbEqX | HinKeysL].
           ++ simpl. left. exact HbEqX.
           ++ simpl. right.
              apply (proj2 IH). right. exact HinKeysL.
Qed.

Theorem in_freq_keys_frequency_list_iff :
  forall x l,
    In x (freq_keys (frequency_list l)) <-> In x l.
Proof.
  intros x l.
  induction l as [| a l IH]; simpl.
  - split; intros Hin; contradiction.
  - rewrite in_freq_keys_add_frequency_list_iff.
    rewrite IH.
    simpl.
    split; intros Hin.
    + destruct Hin as [HxEq | Hinl].
      * left. symmetry. exact HxEq.
      * right. exact Hinl.
    + destruct Hin as [HaEqX | Hinl].
      * left. symmetry. exact HaEqX.
      * right. exact Hinl.
Qed.


(* Extracted target lemma. *)
Theorem frequency_list_complete :
  forall x l,
    In x l ->
    exists n, In (x, n) (frequency_list l).
Proof.
  intros x l Hin.
  apply (proj2 (in_freq_keys_frequency_list_iff x l)) in Hin.
  apply in_freq_keys_exists_pair in Hin.
  exact Hin.
Qed.

End FrequencyLists.
End CoqLoad_068b832b84c6.
