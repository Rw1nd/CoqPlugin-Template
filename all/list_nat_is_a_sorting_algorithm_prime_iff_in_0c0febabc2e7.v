(* Source: extracted_lemmas-gpt/VFA/VFA_8_BagPerm.v
   Target lemma: sorting_algorithm'_preserves_In
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0c0febabc2e7.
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

Lemma count_cons_eq :
  forall v s, count v (v :: s) = S (count v s).
Proof.
  intros v s.
  simpl.
  rewrite Nat.eqb_refl.
  lia.
Qed.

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

Lemma In_count_pos :
  forall x l, In x l -> count x l > 0.
Proof.
  intros x l Hin.
  induction l as [|a l IH].
  - contradiction.
  - simpl in Hin.
    destruct Hin as [Hxa | Hin'].
    + subst a.
      rewrite count_cons_eq.
      apply Nat.lt_0_succ.
    + destruct (a =? x) eqn:E.
      * apply Nat.eqb_eq in E.
        subst a.
        rewrite count_cons_eq.
        apply Nat.lt_0_succ.
      * simpl.
        rewrite E.
        simpl.
        apply IH.
        exact Hin'.
Qed.

Lemma count_pos_In :
  forall x l, count x l > 0 -> In x l.
Proof.
  intros x l Hc.
  induction l as [|a l IH].
  - simpl in Hc.
    lia.
  - simpl in Hc.
    destruct (a =? x) eqn:E.
    + apply Nat.eqb_eq in E.
      subst a.
      left.
      reflexivity.
    + right.
      apply IH.
      lia.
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

Lemma bag_eqv_preserves_In :
  forall b1 b2 x, bag_eqv b1 b2 -> (In x b1 <-> In x b2).
Proof.
  intros b1 b2 x H.
  split; intro Hin.
  - apply count_pos_In.
    rewrite <- (H x).
    apply In_count_pos.
    exact Hin.
  - apply count_pos_In.
    rewrite (H x).
    apply In_count_pos.
    exact Hin.
Qed.

Lemma sorting_algorithm'_bag_eqv :
  forall f al,
    is_a_sorting_algorithm' f ->
    bag_eqv al (f al).
Proof.
  intros f al Hsort.
  exact (proj1 (Hsort al)).
Qed.


(* Extracted target lemma. *)
Lemma sorting_algorithm'_preserves_In :
  forall f,
    is_a_sorting_algorithm' f ->
    forall al x, In x al <-> In x (f al).
Proof.
  intros f Hsort al x.
  apply bag_eqv_preserves_In.
  apply sorting_algorithm'_bag_eqv with (f := f) (al := al).
  exact Hsort.
Qed.

End CoqLoad_0c0febabc2e7.
