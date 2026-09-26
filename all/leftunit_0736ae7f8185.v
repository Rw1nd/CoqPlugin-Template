(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_27_theories_Structures_BinOps.v
   Target lemma: unique_two_sided_unit_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0736ae7f8185.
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

Lemma left_and_right_units_coincide :
  forall e f,
    (forall a, (e <+> a) == a) ->
    (forall a, (a <+> f) == a) ->
    e == f.
Proof.
  intros e f He Hf.
  eapply equ_trans with (b := (e <+> f)).
  - apply equ_sym.
    apply Hf.
  - apply He.
Qed.

Lemma unique_right_unit :
  forall f, (forall a, (a <+> f) == a) -> u == f.
Proof.
  intros f Hf.
  eapply left_and_right_units_coincide with (e := u) (f := f).
  - intro a.
    apply lunit.
  - exact Hf.
Qed.


(* Extracted target lemma. *)
Lemma unique_two_sided_unit_sym :
  forall e,
    (forall a, (e <+> a) == a) ->
    (forall a, (a <+> e) == a) ->
    u == e.
Proof.
  intros e _ He.
  apply unique_right_unit.
  exact He.
Qed.

End UnitFacts.
End AlgebraicFacts.
End CoqLoad_0736ae7f8185.
