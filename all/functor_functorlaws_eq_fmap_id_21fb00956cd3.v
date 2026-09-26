(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_after_id
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_21fb00956cd3.
From Coq.Relations Require Import Relations.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.FunctorLaws.

Require Import Coq.Logic.FunctionalExtensionality.

Lemma compose_id_left_fun :
  forall {A B} (f : A -> B),
    compose f id = f.
Proof.
  intros A B f.
  apply functional_extensionality.
  intro x.
  reflexivity.
Qed.

Section FunctorLawFacts.

Context {F : Type -> Type}.

Context {Functor_F : Functor F}.

Context {FunctorLaws_F : FunctorLaws Functor_F}.

Lemma functor_fmap_fusion :
  forall {T U V} (f : T -> U) (g : U -> V) (x : F T),
    fmap g (fmap f x) = fmap (compose g f) x.
Proof.
  intros T U V f g x.
  symmetry.
  apply fmap_compose.
Qed.

Lemma functor_fmap_function_eq :
  forall {T U} (f g : T -> U) (x : F T),
    f = g ->
    fmap f x = fmap g x.
Proof.
  intros T U f g x H.
  subst.
  reflexivity.
Qed.

Lemma functor_fmap_compose_id_left :
  forall {T U} (f : T -> U) (x : F T),
    fmap (compose f id) x = fmap f x.
Proof.
  intros T U f x.
  apply functor_fmap_function_eq.
  apply compose_id_left_fun.
Qed.


(* Extracted target lemma. *)
Lemma functor_fmap_after_id :
  forall {T U} (f : T -> U) (x : F T),
    fmap f (fmap id x) = fmap f x.
Proof.
  intros T U f x.
  rewrite functor_fmap_fusion.
  apply functor_fmap_compose_id_left.
Qed.

End FunctorLawFacts.
End CoqLoad_21fb00956cd3.
