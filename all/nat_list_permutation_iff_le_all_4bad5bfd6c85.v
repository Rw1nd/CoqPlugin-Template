(* Source: extracted_lemmas-gpt/VFA/VFA_1_Selection.v
   Target lemma: le_all_perm_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4bad5bfd6c85.
From VFA Require Import Perm.

From Stdlib Require Export List.

From Stdlib Require Import Recdef.

From VFA Require Import Multiset.

From Stdlib Require Import Arith Lia PeanoNat.

Import ListNotations.

Inductive sorted : list nat -> Prop :=
  | sorted_nil : sorted []
  | sorted_1 : forall i, sorted [i]
  | sorted_cons :
      forall i j l, i <= j -> sorted (j :: l) -> sorted (i :: j :: l).

Fixpoint select (x : nat) (l : list nat) : nat * list nat :=
  match l with
  | [] => (x, [])
  | h :: t =>
      if x <=? h
      then let (j, l') := select x t in (j, h :: l')
      else let (j, l') := select h t in (j, x :: l')
  end.

Fixpoint selsort (l : list nat) (n : nat) : list nat :=
  match l, n with
  | _, O => []
  | [], _ => []
  | x :: r, S n' => let (y, r') := select x r in y :: selsort r' n'
  end.

Definition is_a_sorting_algorithm (f : list nat -> list nat) :=
  forall al, Permutation al (f al) /\ sorted (f al).

Definition le_all x xs := Forall (fun y => x <= y) xs.

Definition selection_sort (l : list nat) : list nat := selsort l (length l).

Lemma le_all_in :
  forall x xs y, le_all x xs -> In y xs -> x <= y.
Proof.
  intros x xs y Hall.
  induction Hall; simpl; intro Hin.
  - contradiction.
  - destruct Hin as [Hin | Hin].
    + subst. assumption.
    + apply IHHall. assumption.
Qed.

Lemma le_all_perm :
  forall x xs ys, Permutation xs ys -> le_all x xs -> le_all x ys.
Proof.
  intros x xs ys Hperm Hall.
  unfold le_all in *.
  apply Forall_forall.
  intros y Hy.
  apply le_all_in with (y := y) in Hall.
  - exact Hall.
  - eapply Permutation_in.
    + apply Permutation_sym. exact Hperm.
    + exact Hy.
Qed.


(* Extracted target lemma. *)
Lemma le_all_perm_iff :
  forall x xs ys, Permutation xs ys -> (le_all x xs <-> le_all x ys).
Proof.
  intros x xs ys Hperm.
  split; intro H.
  - apply le_all_perm with (xs := xs); assumption.
  - apply le_all_perm with (xs := ys).
    + apply Permutation_sym. exact Hperm.
    + exact H.
Qed.

End CoqLoad_4bad5bfd6c85.
