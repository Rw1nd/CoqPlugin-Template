(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_77_theories_Data_Nat.v
   Target lemma: fold_nat_mult_perm
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_64711cb65c54.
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

Lemma nat_mult_op_spec :
  forall n m, nat_mult_op n m = n * m.
Proof.
  intros n m.
  reflexivity.
Qed.

Lemma Monoid_nat_mult_assoc :
  forall a b c,
    nat_mult_op (nat_mult_op a b) c = nat_mult_op a (nat_mult_op b c).
Proof.
  intros a b c.
  repeat rewrite nat_mult_op_spec.
  symmetry.
  apply PeanoNat.Nat.mul_assoc.
Qed.

Lemma Monoid_nat_mult_comm :
  forall a b, nat_mult_op a b = nat_mult_op b a.
Proof.
  intros a b.
  repeat rewrite nat_mult_op_spec.
  apply PeanoNat.Nat.mul_comm.
Qed.


(* Extracted target lemma. *)
Lemma fold_nat_mult_perm :
  forall xs ys, Permutation xs ys -> fold_nat_mult xs = fold_nat_mult ys.
Proof.
  intros xs ys Hperm.
  induction Hperm.
  - reflexivity.
  - simpl.
    rewrite IHHperm.
    reflexivity.
  - simpl.
    (* Re-associate to expose a common trailing term, then use commutativity. *)
    rewrite <- (Monoid_nat_mult_assoc x y (fold_nat_mult l)).
    rewrite <- (Monoid_nat_mult_assoc y x (fold_nat_mult l)).
    rewrite (Monoid_nat_mult_comm x y).
    reflexivity.
  - rewrite IHHperm1.
    rewrite IHHperm2.
    reflexivity.
Qed.

End CoqLoad_64711cb65c54.
