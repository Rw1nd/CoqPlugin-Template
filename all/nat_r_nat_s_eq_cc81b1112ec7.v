(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_77_theories_Data_Nat.v
   Target lemma: R_nat_S_deterministic
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cc81b1112ec7.
From Coq.Arith Require Arith.

Require Import Coq.Arith.Compare_dec.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Tactics.Consider.

Require Import ExtLib.Tactics.Injection.

Require Import Coq.Arith.Wf_nat.

Require Import Coq.Lists.List.

Require Import Coq.Logic.Eqdep_dec.

Require Import Coq.Relations.Relation_Definitions.

Require Import Coq.Relations.Relation_Operators.

Require Import Coq.Sorting.Permutation.

Require Import Lia.

Import ListNotations.

Inductive R_nat_lt : nat -> nat -> Prop :=
| R_lt : forall n m, n < m -> R_nat_lt n m.

Definition Monoid_nat_plus : Monoid nat :=
  {| monoid_plus := plus; monoid_unit := 0 |}.

Inductive R_nat_S : nat -> nat -> Prop :=
| R_S : forall n, R_nat_S n (S n).

Definition nat_get_eq (n m : nat) (pf : unit -> n = m) :
  n = m :=
  match PeanoNat.Nat.eq_dec n m with
  | left pf => pf
  | right bad => match bad (pf tt) with
                 end
  end.

Definition Monoid_nat_mult : Monoid nat :=
  {| monoid_plus := mult; monoid_unit := 1 |}.

Definition nat_plus_op : nat -> nat -> nat := @monoid_plus nat Monoid_nat_plus.

Definition nat_plus_unit : nat := @monoid_unit nat Monoid_nat_plus.

Definition nat_mult_op : nat -> nat -> nat := @monoid_plus nat Monoid_nat_mult.

Definition nat_mult_unit : nat := @monoid_unit nat Monoid_nat_mult.

Definition fold_nat_plus (xs : list nat) : nat :=
  fold_right nat_plus_op nat_plus_unit xs.

Definition fold_nat_mult (xs : list nat) : nat :=
  fold_right nat_mult_op nat_mult_unit xs.

Lemma R_nat_S_to_eq :
  forall n m, R_nat_S n m -> m = S n.
Proof.
  intros n m H.
  inversion H.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma R_nat_S_deterministic :
  forall n m1 m2, R_nat_S n m1 -> R_nat_S n m2 -> m1 = m2.
Proof.
  intros n m1 m2 H1 H2.
  apply R_nat_S_to_eq in H1.
  apply R_nat_S_to_eq in H2.
  lia.
Qed.

End CoqLoad_cc81b1112ec7.
