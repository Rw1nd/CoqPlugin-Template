(* Source: extracted_lemmas-gpt/VFA/VFA_9_Sort.v
   Target lemma: sorted_iff_sorted_double_prime
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_920146683ee7.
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

Lemma sorted_prime_tail :
  forall x l, sorted' (x :: l) -> sorted' l.
Proof.
  intros x l H.
  unfold sorted' in *.
  intros i j iv jv Hij Hi Hj.
  apply (H (S i) (S j) iv jv).
  - lia.
  - simpl.
    exact Hi.
  - simpl.
    exact Hj.
Qed.

Theorem sorted_implies_sorted_prime :
  forall l, sorted l -> sorted' l.
Proof.
  intros l Hsorted.
  unfold sorted'.
  induction Hsorted as [|x|x y l Hxy Hs IH].
  - intros i j iv jv Hij Hi Hj.
    destruct i; simpl in Hi; discriminate.
  - intros i j iv jv Hij Hi Hj.
    destruct i as [|i']; cbn in Hi.
    + inversion Hi; subst iv.
      destruct j as [|j']; cbn in Hj.
      * exfalso; exact (Nat.lt_irrefl 0 Hij).
      * exfalso.
        assert (j' < length ([] : list nat)) as Hlt.
        { eapply nth_error_some_lt_proved; eauto. }
        simpl in Hlt; lia.
    + exfalso.
      (* When i = S i' but al = [x], nth_error can only return Some at i = 0. *)
      assert (S i' < length (x :: [])) as Hlt
        by (eapply nth_error_some_lt_proved; eauto).
      simpl in Hlt; lia.
  - intros i j iv jv Hij Hi Hj.
    destruct i as [|i'].
    + simpl in Hi.
      inversion Hi; subst iv.
      clear Hi.
      destruct j as [|j']; [inversion Hij|].
      destruct j' as [|j''].
      * simpl in Hj.
        inversion Hj; subst jv.
        exact Hxy.
      * apply Nat.le_trans with (m := y).
        -- exact Hxy.
        -- eapply (IH 0 (S j'') y jv).
           ++ lia.
           ++ simpl; reflexivity.
           ++ simpl in Hj; simpl; exact Hj.
    + destruct j as [|j']; [inversion Hij|].
      simpl in Hi, Hj.
      eapply (IH i' j' iv jv).
      * lia.
      * exact Hi.
      * exact Hj.
Qed.

Theorem sorted_prime_implies_sorted :
  forall l, sorted' l -> sorted l.
Proof.
  induction l as [|x l IH]; intros H.
  - constructor.
  - destruct l as [|y l'].
    + constructor.
    + apply sorted_cons.
      * unfold sorted' in H.
        (* sorted' implies the adjacent elements are ordered *)
        assert (Hlt : 0 < 1) by lia.
        assert (Hn0 : nth_error (x :: y :: l') 0 = Some x) by (simpl; reflexivity).
        assert (Hn1 : nth_error (x :: y :: l') 1 = Some y) by (simpl; reflexivity).
        pose proof (H 0 1 x y Hlt Hn0 Hn1) as Hxy.
        exact Hxy.
      * apply IH.
        apply sorted_prime_tail with (x := x).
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

Corollary sorted_implies_sorted_double_prime :
  forall l, sorted l -> sorted'' l.
Proof.
  intros l H.
  apply sorted_prime_implies_sorted_double_prime.
  apply sorted_implies_sorted_prime.
  exact H.
Qed.

Corollary sorted_double_prime_implies_sorted :
  forall l, sorted'' l -> sorted l.
Proof.
  intros l H.
  apply sorted_prime_implies_sorted.
  apply sorted_double_prime_implies_sorted_prime.
  exact H.
Qed.


(* Extracted target lemma. *)
Theorem sorted_iff_sorted_double_prime :
  forall l, sorted l <-> sorted'' l.
Proof.
  intro l.
  split.
  - apply sorted_implies_sorted_double_prime.
  - apply sorted_double_prime_implies_sorted.
Qed.

End CoqLoad_920146683ee7.
