(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_default
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0f8106024d37.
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

End RoptionFunctional.

Section RoptionMorphisms.

Context {T : Type}.

Variable R : relation T.

End RoptionMorphisms.

Section RoptionMapBind.

Context {T U : Type}.

Variable R : relation T.

Variable S : relation U.

End RoptionMapBind.

Section RoptionDefault.

Context {T : Type}.

Variable R : relation T.


(* Extracted target lemma. *)
Theorem Roption_default :
    forall d1 d2,
      R d1 d2 ->
      forall ox oy,
        Roption R ox oy ->
        R
          (match ox with
           | None => d1
           | Some x => x
           end)
          (match oy with
           | None => d2
           | Some y => y
           end).
  Proof.
    intros d1 d2 Hd ox oy H.
    inversion H; subst; simpl; auto.
  Qed.

End RoptionDefault.
End CoqLoad_0f8106024d37.
