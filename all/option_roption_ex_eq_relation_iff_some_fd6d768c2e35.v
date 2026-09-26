(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_62_theories_Data_Option.v
   Target lemma: Roption_eq_Some_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fd6d768c2e35.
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


(* Extracted target lemma. *)
Theorem Roption_eq_Some_iff :
    forall ox oy,
      Roption R ox oy ->
      ((exists x, ox = Some x) <-> (exists y, oy = Some y)).
  Proof.
    intros ox oy H.
    inversion H; subst; split; intro H1.
    - destruct H1 as [x Hx].
      discriminate.
    - destruct H1 as [y Hy].
      discriminate.
    - eauto.
    - eauto.
  Qed.

End RoptionBasic.
End CoqLoad_fd6d768c2e35.
