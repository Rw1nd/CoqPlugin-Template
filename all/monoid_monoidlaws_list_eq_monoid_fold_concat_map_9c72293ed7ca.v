(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_55_theories_Structures_Monoid.v
   Target lemma: monoid_fold_concat
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9c72293ed7ca.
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

Lemma monoid_unit_left :
    forall x : S,
      mempty <+> x = x.
  Proof.
    intro x.
    first [ apply monoid_lunit | symmetry; apply monoid_lunit ].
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


(* Extracted target lemma. *)
Lemma monoid_fold_concat :
    forall xss : list (list S),
      monoid_fold M (concat xss) =
      monoid_fold M (map (monoid_fold M) xss).
  Proof.
    induction xss as [|xs xss IH]; simpl.
    - reflexivity.
    - rewrite monoid_fold_app.
      rewrite IH.
      reflexivity.
  Qed.

End GenericMonoidFacts.
End CoqLoad_9c72293ed7ca.
