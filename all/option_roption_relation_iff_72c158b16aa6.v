(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_72c158b16aa6.
Require Import Coq.Relations.Relation_Definitions.

Require Import Coq.Classes.RelationClasses.

Require Import Coq.Classes.Morphisms.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Structures.Reducible.

Require Import ExtLib.Structures.Traversable.

Require Import ExtLib.Structures.Applicative.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.FunctorLaws.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Tactics.Consider.

Require ExtLib.Core.EquivDec.

Set Implicit Arguments.

Inductive Roption {T : Type} (R : relation T) : relation (option T) :=
| Roption_None : Roption R None None
| Roption_Some : forall x y, R x y -> Roption R (Some x) (Some y).

Arguments Roption_None {T R}.

Arguments Roption_Some {T R} x y _.

Section RoptionBasic.

Context {T : Type}.

Variable R : relation T.

End RoptionBasic.

Section RoptionRelations.

Context {T : Type}.

Variables R S : relation T.


(* Extracted target lemma. *)
Theorem Roption_iff :
    (forall x y, R x y <-> S x y) ->
    forall ox oy, Roption R ox oy <-> Roption S ox oy.
  Proof.
    intros H ox oy.
    split; intro H0.
    - induction H0.
      + constructor.
      + constructor.
        apply (proj1 (H x y)).
        assumption.
    - induction H0.
      + constructor.
      + constructor.
        apply (proj2 (H x y)).
        assumption.
  Qed.

End RoptionRelations.
End CoqLoad_72c158b16aa6.
