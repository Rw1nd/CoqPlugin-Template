(* Source: extracted_lemmas-gpt/VFA/VFA_9_Sort.v
   Target lemma: sorted_double_prime_tail
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a1fcb4676578.
From VFA Require Import Perm.

Require Import Coq.Arith.Arith.

Require Import Coq.Arith.PeanoNat.

Require Import Coq.Lists.List.

Require Import Coq.Sorting.Permutation.

Require Import Lia.

Import ListNotations.

Inductive sorted : list nat -> Prop :=
  | sorted_nil : sorted []
  | sorted_1 : forall x, sorted [x]
  | sorted_cons :
      forall x y l, x <= y -> sorted (y :: l) -> sorted (x :: y :: l).

Definition is_a_sorting_algorithm (f : list nat -> list nat) :=
  forall al, Permutation al (f al) /\ sorted (f al).

Definition sorted'' (al : list nat) :=
  forall i j, i < j < length al -> nth i al 0 <= nth j al 0.

Definition sorted' (al : list nat) :=
  forall i j iv jv,
    i < j ->
    nth_error al i = Some iv ->
    nth_error al j = Some jv ->
    iv <= jv.

Fixpoint insert (i : nat) (l : list nat) :=
  match l with
  | [] => [i]
  | h :: t => if i <=? h then i :: h :: t else h :: insert i t
  end.

Fixpoint sort (l : list nat) : list nat :=
  match l with
  | [] => []
  | h :: t => insert h (sort t)
  end.


(* Extracted target lemma. *)
Lemma sorted_double_prime_tail :
  forall x l, sorted'' (x :: l) -> sorted'' l.
Proof.
  unfold sorted''.
  intros x l H i j Hij.
  specialize (H (S i) (S j)).
  assert (S i < S j < length (x :: l)) as Hlt by (simpl; lia).
  specialize (H Hlt).
  simpl in H.
  exact H.
Qed.

End CoqLoad_a1fcb4676578.
