(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_55_theories_Structures_Monoid.v
   Target lemma: monoid_assoc_middle_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1f8d720a2141.
Require Import ExtLib.Structures.BinOps.

Require Import Coq.Lists.List.

Import ListNotations.

Section MonoidDefinitions.

Record Monoid (S : Type) : Type := {
    monoid_plus : S -> S -> S;
    monoid_unit : S
  }.

Arguments monoid_plus {S} _ _ _.

Arguments monoid_unit {S} _.

Class MonoidLaws {S : Type} (M : Monoid S) := {
    monoid_assoc : Associative (monoid_plus M) eq;
    monoid_lunit : LeftUnit (monoid_plus M) (monoid_unit M) eq;
    monoid_runit : RightUnit (monoid_plus M) (monoid_unit M) eq
  }.

End MonoidDefinitions.

Fixpoint monoid_fold {S : Type} (M : Monoid S) (xs : list S) : S :=
  match xs with
  | [] => monoid_unit S M
  | x :: xs' => monoid_plus S M x (monoid_fold M xs')
  end.

Fixpoint monoid_fold_left_aux {S : Type} (M : Monoid S) (acc : S) (xs : list S) : S :=
  match xs with
  | [] => acc
  | x :: xs' => monoid_fold_left_aux M (monoid_plus S M acc x) xs'
  end.

Definition monoid_fold_left {S : Type} (M : Monoid S) (xs : list S) : S :=
  monoid_fold_left_aux M (monoid_unit S M) xs.

Section GenericMonoidFacts.

Context {S : Type}.

Context {M : Monoid S}.

Context {ML : MonoidLaws M}.

Local Infix "<+>" := (monoid_plus S M) (at level 50, left associativity).

Local Notation mempty := (monoid_unit S M).

Lemma monoid_assoc_eq :
    forall x y z : S,
      x <+> (y <+> z) = (x <+> y) <+> z.
  Proof.
    intros x y z.
    first [ apply monoid_assoc | symmetry; apply monoid_assoc ].
  Qed.

Lemma monoid_assoc_middle :
    forall a b c d : S,
      a <+> ((b <+> c) <+> d) = ((a <+> b) <+> c) <+> d.
  Proof.
    intros a b c d.
    rewrite monoid_assoc_eq.
    rewrite monoid_assoc_eq.
    reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma monoid_assoc_middle_sym :
    forall a b c d : S,
      ((a <+> b) <+> c) <+> d = a <+> ((b <+> c) <+> d).
  Proof.
    intros a b c d.
    symmetry.
    apply monoid_assoc_middle.
  Qed.

End GenericMonoidFacts.
End CoqLoad_1f8d720a2141.
