(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_55_theories_Structures_Monoid.v
   Target lemma: pair_monoid_hom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aeede595f1af.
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

End MonoidHomomorphismFacts.

Section LawfulMonoidHomomorphismFacts.

Context {A B : Type}.

Context {MA : Monoid A}.

Context {MB : Monoid B}.

Context {LA : MonoidLaws MA}.

Context {LB : MonoidLaws MB}.

Variable h : A -> B.

Hypothesis Hh : MonoidHom MA MB h.

End LawfulMonoidHomomorphismFacts.

Definition product_monoid
  {A B : Type}
  (MA : Monoid A)
  (MB : Monoid B) : Monoid (A * B) :=
  {|
    monoid_plus := fun x y =>
      (monoid_plus A MA (fst x) (fst y), monoid_plus B MB (snd x) (snd y));
    monoid_unit := (monoid_unit A MA, monoid_unit B MB)
  |}.


(* Extracted target lemma. *)
Lemma pair_monoid_hom
  {A B C : Type}
  (MA : Monoid A)
  (MB : Monoid B)
  (MC : Monoid C)
  (f : A -> B)
  (g : A -> C) :
  MonoidHom MA MB f ->
  MonoidHom MA MC g ->
  MonoidHom MA (product_monoid MB MC) (fun x => (f x, g x)).
Proof.
  intros [Hf_unit Hf_plus] [Hg_unit Hg_plus].
  split.
  - simpl.
    rewrite Hf_unit.
    rewrite Hg_unit.
    reflexivity.
  - intros x y.
    simpl.
    rewrite Hf_plus.
    rewrite Hg_plus.
    reflexivity.
Qed.

End CoqLoad_aeede595f1af.
