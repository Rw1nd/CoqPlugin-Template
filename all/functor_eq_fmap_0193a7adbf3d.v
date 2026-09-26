(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_pointwise_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0193a7adbf3d.
From Coq.Relations Require Import Relations.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.FunctorLaws.

Require Import Coq.Logic.FunctionalExtensionality.

Section FunctorLawFacts.

Context {F : Type -> Type}.

Context {Functor_F : Functor F}.

Context {FunctorLaws_F : FunctorLaws Functor_F}.

Lemma functor_fmap_function_eq :
  forall {T U} (f g : T -> U) (x : F T),
    f = g ->
    fmap f x = fmap g x.
Proof.
  intros T U f g x H.
  subst.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma functor_fmap_pointwise_eq :
  forall {T U} (f g : T -> U) (x : F T),
    (forall t : T, f t = g t) ->
    fmap f x = fmap g x.
Proof.
  intros T U f g x H.
  apply functor_fmap_function_eq.
  apply functional_extensionality.
  exact H.
Qed.

End FunctorLawFacts.
End CoqLoad_0193a7adbf3d.
