(* Source: extracted_lemmas-gpt/VFA/VFA_1_Selection.v
   Target lemma: sorted_tail
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_78462a6c13a0.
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

Lemma sorted_cons_inv :
  forall x y l, sorted (x :: y :: l) -> x <= y /\ sorted (y :: l).
Proof.
  intros x y l H.
  inversion H; subst.
  split; assumption.
Qed.


(* Extracted target lemma. *)
Lemma sorted_tail :
  forall x xs, sorted (x :: xs) -> sorted xs.
Proof.
  intros x xs Hs.
  destruct xs as [| y ys].
  - constructor.
  - apply (proj2 (sorted_cons_inv x y ys Hs)).
Qed.

End CoqLoad_78462a6c13a0.
