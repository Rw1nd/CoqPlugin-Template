(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0512dde48147.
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


(* Extracted target lemma. *)
Theorem Roption_map :
    forall (f g : T -> U),
      (forall x y, R x y -> S (f x) (g y)) ->
      forall ox oy,
        Roption R ox oy ->
        Roption S
          (match ox with
           | None => None
           | Some x => Some (f x)
           end)
          (match oy with
           | None => None
           | Some y => Some (g y)
           end).
  Proof.
    intros f g Hfg ox oy H.
    inversion H; subst; simpl.
    - constructor.
    - constructor.
      auto.
  Qed.

End RoptionMapBind.
End CoqLoad_0512dde48147.
