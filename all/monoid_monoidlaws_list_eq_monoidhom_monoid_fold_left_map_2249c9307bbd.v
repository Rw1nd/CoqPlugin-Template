(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_55_theories_Structures_Monoid.v
   Target lemma: monoid_hom_preserves_fold_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2249c9307bbd.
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

Lemma monoid_fold_left_correct :
    forall xs : list S,
      monoid_fold_left M xs = monoid_fold M xs.
  Proof.
    intro xs.
    unfold monoid_fold_left.
    rewrite (monoid_fold_left_aux_correct xs mempty).
    apply monoid_unit_left.
  Qed.

End GenericMonoidFacts.

Definition MonoidHom
  {A B : Type}
  (MA : Monoid A)
  (MB : Monoid B)
  (h : A -> B) : Prop :=
  h (monoid_unit A MA) = monoid_unit B MB /\
  forall x y : A,
    h (monoid_plus A MA x y) = monoid_plus B MB (h x) (h y).

Section MonoidHomomorphismFacts.

Context {A B : Type}.

Context {MA : Monoid A}.

Context {MB : Monoid B}.

Variable h : A -> B.

Hypothesis Hh : MonoidHom MA MB h.

Lemma monoid_hom_preserves_unit :
    h (monoid_unit A MA) = monoid_unit B MB.
  Proof.
    exact (proj1 Hh).
  Qed.

Lemma monoid_hom_preserves_plus :
    forall x y : A,
      h (monoid_plus A MA x y) = monoid_plus B MB (h x) (h y).
  Proof.
    exact (proj2 Hh).
  Qed.

Lemma monoid_hom_preserves_fold :
    forall xs : list A,
      h (monoid_fold MA xs) = monoid_fold MB (map h xs).
  Proof.
    induction xs as [|x xs IH]; simpl.
    - apply monoid_hom_preserves_unit.
    - rewrite monoid_hom_preserves_plus.
      rewrite IH.
      reflexivity.
  Qed.

End MonoidHomomorphismFacts.

Section LawfulMonoidHomomorphismFacts.

Context {A B : Type}.

Context {MA : Monoid A}.

Context {MB : Monoid B}.

Context {LA : MonoidLaws MA}.

Context {LB : MonoidLaws MB}.

Variable h : A -> B.

Hypothesis Hh : MonoidHom MA MB h.


(* Extracted target lemma. *)
Lemma monoid_hom_preserves_fold_left :
    forall xs : list A,
      h (monoid_fold_left MA xs) = monoid_fold_left MB (map h xs).
  Proof.
    intro xs.
    rewrite (@monoid_fold_left_correct A MA LA xs).
    rewrite (@monoid_fold_left_correct B MB LB (map h xs)).
    exact (@monoid_hom_preserves_fold A B MA MB h Hh xs).
  Qed.

End LawfulMonoidHomomorphismFacts.
End CoqLoad_2249c9307bbd.
