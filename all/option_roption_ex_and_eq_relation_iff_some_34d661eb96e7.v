(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_Some_right_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_34d661eb96e7.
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

Lemma Roption_Some_inv_r : forall o y, Roption R o (Some y) -> exists x, o = Some x /\ R x y.
  Proof.
    intros o y H.
    inversion H; subst.
    eauto.
  Qed.


(* Extracted target lemma. *)
Theorem Roption_Some_right_iff :
    forall o y, Roption R o (Some y) <-> exists x, o = Some x /\ R x y.
  Proof.
    intros o y.
    split.
    - intro H.
      now apply Roption_Some_inv_r in H.
    - intros [x [H1 H2]].
      subst.
      constructor.
      exact H2.
  Qed.

End RoptionBasic.
End CoqLoad_34d661eb96e7.
