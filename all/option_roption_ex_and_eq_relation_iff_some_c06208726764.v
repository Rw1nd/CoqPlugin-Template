(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_Some_left_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c06208726764.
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

Lemma Roption_Some_inv_l : forall x o, Roption R (Some x) o -> exists y, o = Some y /\ R x y.
  Proof.
    intros x o H.
    inversion H; subst.
    eauto.
  Qed.


(* Extracted target lemma. *)
Theorem Roption_Some_left_iff :
    forall x o, Roption R (Some x) o <-> exists y, o = Some y /\ R x y.
  Proof.
    intros x o.
    split.
    - intro H.
      now apply Roption_Some_inv_l in H.
    - intros [y [H1 H2]].
      subst.
      constructor.
      exact H2.
  Qed.

End RoptionBasic.
End CoqLoad_c06208726764.
