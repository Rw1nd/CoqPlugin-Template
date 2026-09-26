(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_27_theories_Structures_BinOps.v
   Target lemma: reduce_acc_from_unit
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0a53030ec655.
Require Import Coq.Classes.RelationClasses.

Require Import Coq.Setoids.Setoid.

Require Import Coq.Lists.List.

Import ListNotations.

Set Implicit Arguments.

Unset Strict Implicit.

Unset Printing Implicit Defensive.

Class LeftUnit {A : Type} (equ : A -> A -> Prop) (op : A -> A -> A) (u : A) : Type :=
  lunit : forall a, equ (op u a) a.

Class Associative {A : Type} (equ : A -> A -> Prop) (op : A -> A -> A) : Type :=
  assoc : forall a b c, equ (op (op a b) c) (op a (op b c)).

Class RightUnit {A : Type} (equ : A -> A -> Prop) (op : A -> A -> A) (u : A) : Type :=
  runit : forall a, equ (op a u) a.

Class Commutative {A : Type} (equ : A -> A -> Prop) (op : A -> A -> A) : Type :=
  commut : forall a b, equ (op a b) (op b a).

Section AlgebraicFacts.

Context {A : Type}.

Context {equ : A -> A -> Prop}.

Context {op : A -> A -> A}.

Context {u : A}.

Infix "==" := equ (at level 70).

Infix "<+>" := op (at level 50, left associativity).

Context (equ_refl : forall a, a == a).

Context (equ_sym : forall a b, a == b -> b == a).

Context (equ_trans : forall a b c, a == b -> b == c -> a == c).

Context (op_compat : forall a a' b b', a == a' -> b == b' -> (a <+> b) == (a' <+> b')).

Section LeftUnitFacts.

Context `{LU : LeftUnit (A:=A) equ op u}.

End LeftUnitFacts.

Section RightUnitFacts.

Context `{RU : RightUnit (A:=A) equ op u}.

End RightUnitFacts.

Section UnitFacts.

Context `{LU : LeftUnit (A:=A) equ op u}.

Context `{RU : RightUnit (A:=A) equ op u}.

End UnitFacts.

Section AssociativeFacts.

Context `{AS : Associative (A:=A) equ op}.

End AssociativeFacts.

Section CommutativeFacts.

Context `{CM : Commutative (A:=A) equ op}.

End CommutativeFacts.

Section CommutativeUnitFacts.

Context `{LU : LeftUnit (A:=A) equ op u}.

Context `{RU : RightUnit (A:=A) equ op u}.

Context `{CM : Commutative (A:=A) equ op}.

End CommutativeUnitFacts.

Section ACFacts.

Context `{AS : Associative (A:=A) equ op}.

Context `{CM : Commutative (A:=A) equ op}.

End ACFacts.

Fixpoint reduce (xs : list A) : A :=
  match xs with
  | [] => u
  | x :: xs' => x <+> reduce xs'
  end.

Fixpoint reduce_acc (acc : A) (xs : list A) : A :=
  match xs with
  | [] => acc
  | x :: xs' => reduce_acc (acc <+> x) xs'
  end.

Section ReductionBasicFacts.

Section WithRightUnit.

Context `{RU : RightUnit (A:=A) equ op u}.

End WithRightUnit.

End ReductionBasicFacts.

Section ReductionAppendFacts.

Context `{LU : LeftUnit (A:=A) equ op u}.

Context `{AS : Associative (A:=A) equ op}.

End ReductionAppendFacts.

Section ReductionAccumulatorFacts.

Context `{RU : RightUnit (A:=A) equ op u}.

Context `{AS : Associative (A:=A) equ op}.

Lemma reduce_acc_correct :
  forall acc xs, reduce_acc acc xs == (acc <+> reduce xs).
Proof.
  intros acc xs.
  revert acc.
  induction xs as [|x xs IH]; intro acc.
  - simpl.
    apply equ_sym.
    apply runit.
  - simpl.
    eapply equ_trans with (b := ((acc <+> x) <+> reduce xs)).
    + apply IH.
    + apply assoc.
Qed.

End ReductionAccumulatorFacts.

Section ReductionAccumulatorUnitFacts.

Context `{LU : LeftUnit (A:=A) equ op u}.

Context `{RU : RightUnit (A:=A) equ op u}.

Context `{AS : Associative (A:=A) equ op}.


(* Extracted target lemma. *)
Lemma reduce_acc_from_unit :
  forall xs, reduce_acc u xs == reduce xs.
Proof.
  intro xs.
  eapply equ_trans with (b := (u <+> reduce xs)).
  - apply reduce_acc_correct.
  - apply lunit.
Qed.

End ReductionAccumulatorUnitFacts.
End AlgebraicFacts.
End CoqLoad_0a53030ec655.
