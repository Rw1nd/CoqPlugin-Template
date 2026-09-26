(* Source: extracted_lemmas-gpt/VFA/VFA_8_BagPerm.v
   Target lemma: sorted_head_le_all
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9bb5df4fadb7.
From Stdlib Require Import Strings.String.

From Stdlib Require Import Setoid Morphisms.

From VFA Require Import Perm.

From VFA Require Import Sort.

From Stdlib Require Import Lists.List Arith.PeanoNat Lia.

Import ListNotations.

Definition manual_grade_for_permutations_vs_multiset :
  option (nat * string) := None.

Definition bag := list nat.

Fixpoint count (v : nat) (s : bag) : nat :=
  match s with
  | [] => 0
  | h :: t => (if h =? v then 1 else 0) + count v t
  end.

Definition bag_eqv (b1 b2 : bag) : Prop :=
  forall n, count n b1 = count n b2.

Definition is_a_sorting_algorithm' (f : list nat -> list nat) :=
  forall al, bag_eqv al (f al) /\ sorted (f al).

Lemma count_app :
  forall v s1 s2, count v (s1 ++ s2) = count v s1 + count v s2.
Proof.
  intros v s1 s2.
  induction s1 as [|h t IH].
  - simpl.
    lia.
  - simpl.
    rewrite IH.
    destruct (h =? v).
    all: lia.
Qed.

Lemma bag_eqv_refl :
  forall b, bag_eqv b b.
Proof.
  intros b n.
  reflexivity.
Qed.

Lemma bag_eqv_sym :
  forall b1 b2, bag_eqv b1 b2 -> bag_eqv b2 b1.
Proof.
  intros b1 b2 H n.
  symmetry.
  apply H.
Qed.

Lemma bag_eqv_trans :
  forall b1 b2 b3, bag_eqv b1 b2 -> bag_eqv b2 b3 -> bag_eqv b1 b3.
Proof.
  intros b1 b2 b3 H12 H23 n.
  rewrite (H12 n).
  apply H23.
Qed.

Global Instance bag_eqv_equivalence : Equivalence bag_eqv.
Proof.
  split.
  - exact bag_eqv_refl.
  - exact bag_eqv_sym.
  - exact bag_eqv_trans.
Qed.

Lemma bag_eqv_cons :
  forall x b1 b2, bag_eqv b1 b2 -> bag_eqv (x :: b1) (x :: b2).
Proof.
  intros x b1 b2 H n.
  simpl.
  rewrite (H n).
  reflexivity.
Qed.

Lemma bag_eqv_app :
  forall b1 b1' b2 b2',
    bag_eqv b1 b1' ->
    bag_eqv b2 b2' ->
    bag_eqv (b1 ++ b2) (b1' ++ b2').
Proof.
  intros b1 b1' b2 b2' H1 H2 n.
  repeat rewrite count_app.
  rewrite (H1 n), (H2 n).
  reflexivity.
Qed.

Global Instance count_proper : Proper (eq ==> bag_eqv ==> eq) count.
Proof.
  intros x y Hxy b1 b2 Hb.
  subst y.
  apply Hb.
Qed.

Global Instance cons_bag_eqv_proper (x : nat) :
  Proper (bag_eqv ==> bag_eqv) (@cons nat x).
Proof.
  intros b1 b2 Hb.
  apply bag_eqv_cons.
  exact Hb.
Qed.

Global Instance app_bag_eqv_proper :
  Proper (bag_eqv ==> bag_eqv ==> bag_eqv) (@app nat).
Proof.
  intros b1 b1' Hb1 b2 b2' Hb2.
  apply bag_eqv_app.
  - exact Hb1.
  - exact Hb2.
Qed.

Lemma sorted_pair_inv :
  forall x y l, sorted (x :: y :: l) -> x <= y /\ sorted (y :: l).
Proof.
  intros x y l Hs.
  inversion Hs.
  subst.
  split; assumption.
Qed.

Lemma sorted_head_le_next :
  forall x y l, sorted (x :: y :: l) -> x <= y.
Proof.
  intros x y l Hs.
  exact (proj1 (sorted_pair_inv x y l Hs)).
Qed.

Lemma sorted_tail_of_pair :
  forall x y l, sorted (x :: y :: l) -> sorted (y :: l).
Proof.
  intros x y l Hs.
  exact (proj2 (sorted_pair_inv x y l Hs)).
Qed.


(* Extracted target lemma. *)
Lemma sorted_head_le_all :
  forall x l, sorted (x :: l) -> forall z, In z l -> x <= z.
Proof.
  intros x l Hs.
  revert x Hs.
  induction l as [|a l IH]; intros x Hsorted z Hz.
  - inversion Hz.
  - simpl in Hz.
    destruct Hz as [Hz | Hz].
    + subst a.
      apply (sorted_head_le_next x z l Hsorted).
    + assert (Htail : sorted (a :: l)).
      {
        apply (sorted_tail_of_pair x a l Hsorted).
      }
      eapply Nat.le_trans.
      * apply (sorted_head_le_next x a l Hsorted).
      * apply (IH a Htail z Hz).
Qed.

End CoqLoad_9bb5df4fadb7.
