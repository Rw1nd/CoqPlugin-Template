(* Source: extracted_lemmas-gpt/VFA/VFA_8_BagPerm.v
   Target lemma: count_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_501b84dc717a.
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

End CoqLoad_501b84dc717a.
