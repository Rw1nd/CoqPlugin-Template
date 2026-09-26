(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_55_theories_Structures_Monoid.v
   Target lemma: monoid_fold_left_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_309c339e29f5.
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

Lemma monoid_assoc_eq_sym :
    forall x y z : S,
      (x <+> y) <+> z = x <+> (y <+> z).
  Proof.
    intros x y z.
    symmetry.
    apply monoid_assoc_eq.
  Qed.

Lemma monoid_unit_left :
    forall x : S,
      mempty <+> x = x.
  Proof.
    intro x.
    first [ apply monoid_lunit | symmetry; apply monoid_lunit ].
  Qed.

Lemma monoid_unit_right :
    forall x : S,
      x <+> mempty = x.
  Proof.
    intro x.
    first [ apply monoid_runit | symmetry; apply monoid_runit ].
  Qed.

Lemma monoid_fold_app :
    forall xs ys : list S,
      monoid_fold M (xs ++ ys) = monoid_fold M xs <+> monoid_fold M ys.
  Proof.
    induction xs as [|x xs IH]; intro ys; simpl.
    - symmetry.
      apply monoid_unit_left.
    - rewrite (IH ys).
      apply monoid_assoc_eq.
  Qed.

Lemma monoid_fold_left_aux_correct :
    forall xs : list S,
    forall acc : S,
      monoid_fold_left_aux M acc xs = acc <+> monoid_fold M xs.
  Proof.
    induction xs as [|x xs IH]; intro acc; simpl.
    - symmetry.
      apply monoid_unit_right.
    - rewrite (IH (acc <+> x)).
      apply monoid_assoc_eq_sym.
  Qed.

Lemma monoid_fold_left_aux_app :
    forall xs ys : list S,
    forall acc : S,
      monoid_fold_left_aux M acc (xs ++ ys) =
      monoid_fold_left_aux M (monoid_fold_left_aux M acc xs) ys.
  Proof.
    intros xs ys acc.
    rewrite (monoid_fold_left_aux_correct (xs ++ ys) acc).
    rewrite (monoid_fold_left_aux_correct ys (monoid_fold_left_aux M acc xs)).
    rewrite (monoid_fold_left_aux_correct xs acc).
    rewrite monoid_fold_app.
    apply monoid_assoc_eq.
  Qed.


(* Extracted target lemma. *)
Lemma monoid_fold_left_app :
    forall xs ys : list S,
      monoid_fold_left M (xs ++ ys) =
      monoid_fold_left_aux M (monoid_fold_left M xs) ys.
  Proof.
    intros xs ys.
    unfold monoid_fold_left.
    apply (monoid_fold_left_aux_app xs ys mempty).
  Qed.

End GenericMonoidFacts.
End CoqLoad_309c339e29f5.
