(* Source: extracted_lemmas-gpt/VFA/VFA_8_BagPerm.v
   Target lemma: count_zero_iff_not_In
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c56e1b672637.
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

Lemma not_In_of_count_zero :
  forall x l, count x l = 0 -> ~ In x l.
Proof.
  intros x l Hc Hin.
  apply In_count_pos in Hin.
  lia.
Qed.

Lemma count_zero_of_not_In :
  forall x l, ~ In x l -> count x l = 0.
Proof.
  intros x l Hnot.
  induction l as [|a l IH].
  - reflexivity.
  - simpl.
    destruct (a =? x) eqn:E.
    + apply Nat.eqb_eq in E.
      subst a.
      exfalso.
      apply Hnot.
      left.
      reflexivity.
    + simpl.
      apply IH.
      intro Hin.
      apply Hnot.
      right.
      exact Hin.
Qed.


(* Extracted target lemma. *)
Lemma count_zero_iff_not_In :
  forall x l, count x l = 0 <-> ~ In x l.
Proof.
  intros x l.
  split.
  - apply not_In_of_count_zero.
  - apply count_zero_of_not_In.
Qed.

End CoqLoad_c56e1b672637.
