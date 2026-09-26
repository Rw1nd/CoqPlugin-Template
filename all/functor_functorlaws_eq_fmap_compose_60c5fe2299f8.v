(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_compose
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_60c5fe2299f8.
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
Lemma functor_fmap_compose :
  forall {T U V} (f : T -> U) (g : U -> V) (x : F T),
    fmap (compose g f) x = fmap g (fmap f x).
Proof.
  intros T U V f g x.
  apply fmap_compose.
Qed.

End FunctorLawFacts.
End CoqLoad_60c5fe2299f8.
