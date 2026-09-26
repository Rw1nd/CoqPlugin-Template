(* Source: extracted_lemmas-gpt/VFA/VFA_8_BagPerm.v
   Target lemma: bag_eqv_count
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_793de2c4a08b.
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


(* Extracted target lemma. *)
Lemma bag_eqv_count :
  forall b1 b2 n, bag_eqv b1 b2 -> count n b1 = count n b2.
Proof.
  intros b1 b2 n H.
  apply H.
Qed.

End CoqLoad_793de2c4a08b.
