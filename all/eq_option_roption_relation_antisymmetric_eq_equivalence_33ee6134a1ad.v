(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_Antisymmetric
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_33ee6134a1ad.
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


(* Extracted target lemma. *)
Theorem Roption_Antisymmetric :
    @Antisymmetric T (@eq T) _ R ->
    @Antisymmetric (option T) (@eq (option T)) _ (Roption R).
  Proof.
    intros HA.
    red in HA.
    red.
    intros ox oy Hxy Hyx.
    destruct Hxy.
    - reflexivity.
    - inversion Hyx; subst.
      f_equal.
      eapply HA; eauto.
  Qed.

End RoptionClasses.
End CoqLoad_33ee6134a1ad.
