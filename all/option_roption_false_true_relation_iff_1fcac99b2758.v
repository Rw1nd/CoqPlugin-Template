(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_match_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1fcac99b2758.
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
Theorem Roption_match_iff :
    forall ox oy,
      Roption R ox oy <->
      match ox, oy with
      | None, None => True
      | Some x, Some y => R x y
      | _, _ => False
      end.
  Proof.
    intros ox oy.
    destruct ox as [x|]; destruct oy as [y|]; simpl.
    - (* ox = Some x, oy = Some y *)
      split; intro H.
      + now apply Roption_Some_inv in H; exact H.
      + constructor; exact H.
    - (* ox = Some x, oy = None *)
      split; intro H.
      + inversion H.
      + exfalso; exact H.
    - (* ox = None, oy = Some y *)
      split; intro H.
      + inversion H.
      + exfalso; exact H.
    - (* ox = None, oy = None *)
      split; intro H.
      + exact I.
      + constructor.
  Qed.

End RoptionBasic.
End CoqLoad_1fcac99b2758.
