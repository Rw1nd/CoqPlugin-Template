(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_compose_assoc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f70a375e2d46.
From Coq.Relations Require Import Relations.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.FunctorLaws.

Require Import Coq.Logic.FunctionalExtensionality.

Lemma compose_assoc_fun :
  forall {A B C D} (f : A -> B) (g : B -> C) (h : C -> D),
    compose h (compose g f) = compose (compose h g) f.
Proof.
  intros A B C D f g h.
  apply functional_extensionality.
  intro x.
  reflexivity.
Qed.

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
Lemma functor_fmap_compose_assoc :
  forall {A B C D} (f : A -> B) (g : B -> C) (h : C -> D) (x : F A),
    fmap (compose h (compose g f)) x = fmap (compose (compose h g) f) x.
Proof.
  intros A B C D f g h x.
  apply functor_fmap_function_eq.
  apply compose_assoc_fun.
Qed.

End FunctorLawFacts.
End CoqLoad_f70a375e2d46.
