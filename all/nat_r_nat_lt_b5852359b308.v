(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_77_theories_Data_Nat.v
   Target lemma: R_nat_lt_induction
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b5852359b308.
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

Lemma R_nat_lt_to_lt :
  forall n m, R_nat_lt n m -> n < m.
Proof.
  intros n m H.
  inversion H.
  assumption.
Qed.

Lemma R_nat_lt_wf :
  well_founded R_nat_lt.
Proof.
  intro n.
  induction (lt_wf n) as [n Hrec IH].
  constructor.
  intros y Hy.
  apply IH.
  apply R_nat_lt_to_lt in Hy.
  exact Hy.
Qed.


(* Extracted target lemma. *)
Theorem R_nat_lt_induction :
  forall P : nat -> Prop,
    (forall n, (forall m, R_nat_lt m n -> P m) -> P n) ->
    forall n, P n.
Proof.
  intros P Hstep n.
  revert n.
  apply (well_founded_induction R_nat_lt_wf).
  intros x IH.
  apply Hstep.
  intros m Hmx.
  apply IH.
  exact Hmx.
Qed.

End CoqLoad_b5852359b308.
