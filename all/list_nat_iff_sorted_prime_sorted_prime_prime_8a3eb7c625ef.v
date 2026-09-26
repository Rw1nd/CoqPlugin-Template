(* Source: extracted_lemmas-gpt/VFA/VFA_9_Sort.v
   Target lemma: sorted_prime_iff_sorted_double_prime
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8a3eb7c625ef.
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

Lemma nth_error_some_lt_proved :
  forall (A : Type) (l : list A) n x,
    nth_error l n = Some x ->
    n < length l.
Proof.
  intros A l n x Hsome.
  (* Use the standard equivalence: nth_error <> None <-> n < length l *)
  apply (proj1 (nth_error_Some (A := A) l n)).
  intro Hnone.
  rewrite Hsome in Hnone.
  discriminate.
Qed.

Lemma nth_error_exists_of_lt :
  forall (A : Type) (l : list A) n,
    n < length l ->
    exists x, nth_error l n = Some x.
Proof.
  induction l as [|a l IH]; intros n Hlt; destruct n; simpl in *.
  - lia.
  - lia.
  - exists a.
    reflexivity.
  - apply IH.
    lia.
Qed.

Lemma nth_error_to_nth :
  forall (A : Type) (l : list A) n x d,
    nth_error l n = Some x ->
    nth n l d = x.
Proof.
  induction l as [|a l IH]; intros n x d H.
  - destruct n; simpl in H; discriminate.
  - destruct n; simpl in *.
    + inversion H; subst; reflexivity.
    + apply IH.
      exact H.
Qed.

Theorem sorted_prime_implies_sorted_double_prime :
  forall al, sorted' al -> sorted'' al.
Proof.
  unfold sorted', sorted''.
  intros al H i j Hij.
  destruct (nth_error_exists_of_lt nat al i) as [iv Hi].
  { lia. }
  destruct (nth_error_exists_of_lt nat al j) as [jv Hj].
  { lia. }
  rewrite (nth_error_to_nth nat al i iv 0 Hi).
  rewrite (nth_error_to_nth nat al j jv 0 Hj).
  apply (H i j iv jv).
  - lia.
  - exact Hi.
  - exact Hj.
Qed.

Theorem sorted_double_prime_implies_sorted_prime :
  forall al, sorted'' al -> sorted' al.
Proof.
  unfold sorted'', sorted'.
  intros al H i j iv jv Hij Hi Hj.
  assert (Hi_lt : i < length al).
  { eapply nth_error_some_lt_proved; eauto. }
  assert (Hj_lt : j < length al).
  { eapply nth_error_some_lt_proved; eauto. }
  specialize (H i j).
  assert (i < j < length al) as Hlt by lia.
  specialize (H Hlt).
  rewrite (nth_error_to_nth nat al i iv 0 Hi) in H.
  rewrite (nth_error_to_nth nat al j jv 0 Hj) in H.
  exact H.
Qed.


(* Extracted target lemma. *)
Theorem sorted_prime_iff_sorted_double_prime :
  forall l, sorted' l <-> sorted'' l.
Proof.
  intro l.
  split.
  - apply sorted_prime_implies_sorted_double_prime.
  - apply sorted_double_prime_implies_sorted_prime.
Qed.

End CoqLoad_8a3eb7c625ef.
