(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_preserves_idempotent_function
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5d5d65beb33c.
From Coq.Relations Require Import Relations.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.FunctorLaws.

Require Import Coq.Logic.FunctionalExtensionality.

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

Lemma functor_fmap_preserves_idempotent :
  forall {T} (f : T -> T),
    (forall t : T, f (f t) = f t) ->
    forall x : F T, fmap f (fmap f x) = fmap f x.
Proof.
  intros T f Hid x.
  rewrite functor_fmap_fusion.
  apply functor_fmap_pointwise_eq.
  exact Hid.
Qed.


(* Extracted target lemma. *)
Lemma functor_fmap_preserves_idempotent_function :
  forall {T} (f : T -> T),
    (forall t : T, f (f t) = f t) ->
    compose (@fmap F Functor_F T T f) (@fmap F Functor_F T T f) =
    @fmap F Functor_F T T f.
Proof.
  intros T f Hid.
  apply functional_extensionality.
  intro x.
  change (@fmap F Functor_F T T f (@fmap F Functor_F T T f x) = @fmap F Functor_F T T f x).
  apply functor_fmap_preserves_idempotent.
  exact Hid.
Qed.

End FunctorLawFacts.
End CoqLoad_5d5d65beb33c.
