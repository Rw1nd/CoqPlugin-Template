(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_27_theories_Structures_BinOps.v
   Target lemma: interchange
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a6bb70528474.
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

Lemma swap_inside_right :
  forall a b c, (a <+> (b <+> c)) == (b <+> (a <+> c)).
Proof.
  intros a b c.
  eapply equ_trans with (b := ((a <+> b) <+> c)).
  - apply equ_sym.
    apply assoc.
  - eapply equ_trans with (b := ((b <+> a) <+> c)).
    + apply op_congr_left.
      apply commut.
    + apply assoc.
Qed.


(* Extracted target lemma. *)
Lemma interchange :
  forall a b c d, ((a <+> b) <+> (c <+> d)) == ((a <+> c) <+> (b <+> d)).
Proof.
  intros a b c d.
  eapply equ_trans with (b := (a <+> (b <+> (c <+> d)))).
  - apply assoc.
  - eapply equ_trans with (b := (a <+> (c <+> (b <+> d)))).
    + apply op_congr_right.
      apply swap_inside_right.
    + apply equ_sym.
      apply assoc.
Qed.

End ACFacts.
End AlgebraicFacts.
End CoqLoad_a6bb70528474.
