(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_Some_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5e9d7eb01ffd.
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

Lemma Roption_Some_inv : forall x y, Roption R (Some x) (Some y) -> R x y.
  Proof.
    intros x y H.
    inversion H.
    assumption.
  Qed.


(* Extracted target lemma. *)
Theorem Roption_Some_iff : forall x y, Roption R (Some x) (Some y) <-> R x y.
  Proof.
    intros x y.
    split.
    - intro H.
      now apply Roption_Some_inv in H.
    - intro H.
      constructor.
      exact H.
  Qed.

End RoptionBasic.
End CoqLoad_5e9d7eb01ffd.
