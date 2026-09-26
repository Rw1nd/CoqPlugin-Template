(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_eq_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_67ce239017f4.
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

End RoptionDefault.

Section RoptionEquality.

Context {T : Type}.

Theorem Roption_eq_iff :
    forall ox oy : option T,
      Roption (@eq T) ox oy <-> ox = oy.
  Proof.
    intros ox oy.
    split.
    - intro H.
      inversion H; subst; reflexivity.
    - intro H.
      subst.
      destruct oy as [y|].
      + constructor.
        reflexivity.
      + constructor.
  Qed.


(* Extracted target lemma. *)
Theorem Roption_eq_intro :
    forall ox oy : option T,
      ox = oy -> Roption (@eq T) ox oy.
  Proof.
    intros ox oy H.
    apply (proj2 (Roption_eq_iff ox oy)).
    exact H.
  Qed.

End RoptionEquality.
End CoqLoad_67ce239017f4.
