(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_Equivalence
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_712c99512520.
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

Theorem Roption_Reflexive :
    Reflexive R -> Reflexive (Roption R).
  Proof.
    intros HR [x|].
    - constructor.
      apply HR.
    - constructor.
  Qed.

Theorem Roption_Symmetric :
    Symmetric R -> Symmetric (Roption R).
  Proof.
    intros HS ox oy H.
    inversion H; subst.
    - constructor.
    - constructor.
      now apply HS.
  Qed.

Theorem Roption_Transitive :
    Transitive R -> Transitive (Roption R).
  Proof.
    intros HT ox oy oz Hxy Hyz.
    destruct Hxy.
    - inversion Hyz.
      constructor.
    - inversion Hyz; subst.
      constructor.
      eapply HT; eauto.
  Qed.


(* Extracted target lemma. *)
Theorem Roption_Equivalence :
    Equivalence R -> Equivalence (Roption R).
  Proof.
    intros Heq.
    destruct Heq as [Hrefl Hsym Htrans].
    constructor.
    - apply Roption_Reflexive.
      exact Hrefl.
    - apply Roption_Symmetric.
      exact Hsym.
    - apply Roption_Transitive.
      exact Htrans.
  Qed.

End RoptionClasses.
End CoqLoad_712c99512520.
