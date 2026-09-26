(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_left_unique
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_79d49d905c33.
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
Theorem Roption_left_unique :
    (forall x y z, R x z -> R y z -> x = y) ->
    forall ox oy oz, Roption R ox oz -> Roption R oy oz -> ox = oy.
  Proof.
    intros Huniq ox oy oz Hxz Hyz.
    destruct Hxz.
    - inversion Hyz.
      reflexivity.
    - inversion Hyz; subst.
      f_equal.
      eapply Huniq; eauto.
  Qed.

End RoptionFunctional.
End CoqLoad_79d49d905c33.
