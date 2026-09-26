(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_function_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_63c315336111.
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
Lemma functor_fmap_function_eq :
  forall {T U} (f g : T -> U) (x : F T),
    f = g ->
    fmap f x = fmap g x.
Proof.
  intros T U f g x H.
  subst.
  reflexivity.
Qed.

End FunctorLawFacts.
End CoqLoad_63c315336111.
