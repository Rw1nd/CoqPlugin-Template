(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_value_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c2c9d18b9d6d.
From Coq.Relations Require Import Relations.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.FunctorLaws.

Require Import Coq.Logic.FunctionalExtensionality.

Section FunctorLawFacts.

Context {F : Type -> Type}.

Context {Functor_F : Functor F}.

Context {FunctorLaws_F : FunctorLaws Functor_F}.


(* Extracted target lemma. *)
Lemma functor_fmap_value_eq :
  forall {T U} (f : T -> U) (x y : F T),
    x = y ->
    fmap f x = fmap f y.
Proof.
  intros T U f x y H.
  subst.
  reflexivity.
Qed.

End FunctorLawFacts.
End CoqLoad_c2c9d18b9d6d.
