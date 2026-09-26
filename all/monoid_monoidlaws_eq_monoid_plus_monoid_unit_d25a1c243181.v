(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_55_theories_Structures_Monoid.v
   Target lemma: monoid_unit_unique
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d25a1c243181.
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

Lemma monoid_unit_right :
    forall x : S,
      x <+> mempty = x.
  Proof.
    intro x.
    first [ apply monoid_runit | symmetry; apply monoid_runit ].
  Qed.

Lemma monoid_left_right_identity_equal :
    forall l r : S,
      (forall x : S, l <+> x = x) ->
      (forall x : S, x <+> r = x) ->
      l = r.
  Proof.
    intros l r Hl Hr.
    pose proof (Hl r) as H1.
    pose proof (Hr l) as H2.
    rewrite H2 in H1.
    exact H1.
  Qed.


(* Extracted target lemma. *)
Lemma monoid_unit_unique :
    forall e' : S,
      (forall x : S, e' <+> x = x) ->
      (forall x : S, x <+> e' = x) ->
      e' = mempty.
  Proof.
    intros e' Hl Hr.
    apply (monoid_left_right_identity_equal e' mempty).
    - exact Hl.
    - apply monoid_unit_right.
  Qed.

End GenericMonoidFacts.
End CoqLoad_d25a1c243181.
