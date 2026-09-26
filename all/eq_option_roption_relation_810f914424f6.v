(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_right_unique
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_810f914424f6.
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

End RoptionRelations.

Section RoptionClasses.

Context {T : Type}.

Variable R : relation T.

End RoptionClasses.

Section RoptionFunctional.

Context {T : Type}.

Variable R : relation T.


(* Extracted target lemma. *)
Theorem Roption_right_unique :
    (forall x y z, R x y -> R x z -> y = z) ->
    forall ox oy oz, Roption R ox oy -> Roption R ox oz -> oy = oz.
  Proof.
    intros Huniq ox oy oz Hxy Hxz.
    destruct Hxy.
    - inversion Hxz.
      reflexivity.
    - inversion Hxz; subst.
      f_equal.
      eapply Huniq; eauto.
  Qed.

End RoptionFunctional.
End CoqLoad_810f914424f6.
