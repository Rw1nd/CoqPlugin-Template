(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_27_theories_Structures_BinOps.v
   Target lemma: insert_both_units
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c28e075be441.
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

Lemma op_congr_left :
  forall a a' b, a == a' -> (a <+> b) == (a' <+> b).
Proof.
  intros a a' b H.
  apply op_compat.
  exact H.
  apply equ_refl.
Qed.

Lemma op_congr_right :
  forall a b b', b == b' -> (a <+> b) == (a <+> b').
Proof.
  intros a b b' H.
  apply op_compat.
  apply equ_refl.
  exact H.
Qed.

Section LeftUnitFacts.

Context `{LU : LeftUnit (A:=A) equ op u}.

End LeftUnitFacts.

Section RightUnitFacts.

Context `{RU : RightUnit (A:=A) equ op u}.

Lemma remove_inner_right_unit :
  forall a b, ((a <+> u) <+> b) == (a <+> b).
Proof.
  intros a b.
  apply op_congr_left.
  apply runit.
Qed.

End RightUnitFacts.

Section UnitFacts.

Context `{LU : LeftUnit (A:=A) equ op u}.

Context `{RU : RightUnit (A:=A) equ op u}.

Lemma remove_both_units :
  forall a b, (((a <+> u) <+> (u <+> b))) == (a <+> b).
Proof.
  intros a b.
  eapply equ_trans with (b := ((a <+> u) <+> b)).
  - apply op_congr_right.
    apply lunit.
  - apply remove_inner_right_unit.
Qed.


(* Extracted target lemma. *)
Lemma insert_both_units :
  forall a b, (a <+> b) == (((a <+> u) <+> (u <+> b))).
Proof.
  intros a b.
  apply equ_sym.
  apply remove_both_units.
Qed.

End UnitFacts.
End AlgebraicFacts.
End CoqLoad_c28e075be441.
