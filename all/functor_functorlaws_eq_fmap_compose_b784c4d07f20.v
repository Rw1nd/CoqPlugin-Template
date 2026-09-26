(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_fusion
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b784c4d07f20.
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
Lemma functor_fmap_fusion :
  forall {T U V} (f : T -> U) (g : U -> V) (x : F T),
    fmap g (fmap f x) = fmap (compose g f) x.
Proof.
  intros T U V f g x.
  symmetry.
  apply fmap_compose.
Qed.

End FunctorLawFacts.
End CoqLoad_b784c4d07f20.
