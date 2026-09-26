(* Source: extracted_lemmas-gpt/VFA/VFA_1_Selection.v
   Target lemma: sorted_head_le_any
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bafc9c9ebd1d.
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

Lemma le_all_trans :
  forall x y xs, x <= y -> le_all y xs -> le_all x xs.
Proof.
  intros x y xs Hxy Hall.
  induction Hall.
  - constructor.
  - constructor.
    + lia.
    + apply IHHall.
Qed.

Lemma sorted_cons_inv :
  forall x y l, sorted (x :: y :: l) -> x <= y /\ sorted (y :: l).
Proof.
  intros x y l H.
  inversion H; subst.
  split; assumption.
Qed.

Lemma sorted_le_all :
  forall x xs, sorted (x :: xs) -> le_all x xs.
Proof.
  intros x xs; revert x.
  induction xs as [| y ys IH]; intros x Hs.
  - constructor.
  - destruct (sorted_cons_inv x y ys Hs) as [Hxy Hsorted].
    constructor.
    + exact Hxy.
    + eapply le_all_trans.
      * exact Hxy.
      * apply IH. exact Hsorted.
Qed.


(* Extracted target lemma. *)
Lemma sorted_head_le_any :
  forall x xs y, sorted (x :: xs) -> In y (x :: xs) -> x <= y.
Proof.
  intros x xs y Hs Hin.
  destruct Hin as [Hin | Hin].
  - subst. lia.
  - apply le_all_in with (xs := xs) (y := y).
    + apply sorted_le_all. exact Hs.
    + exact Hin.
Qed.

End CoqLoad_bafc9c9ebd1d.
