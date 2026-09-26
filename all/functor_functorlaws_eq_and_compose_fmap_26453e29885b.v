(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_preserves_isomorphism_function
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_26453e29885b.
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

Lemma functor_fmap_preserves_inverse_left :
  forall {T U} (f : T -> U) (g : U -> T),
    (forall t : T, g (f t) = t) ->
    forall x : F T, fmap g (fmap f x) = x.
Proof.
  intros T U f g Hinv x.
  rewrite functor_fmap_fusion.
  transitivity (fmap id x).
  - apply functor_fmap_pointwise_eq.
    exact Hinv.
  - apply fmap_id.
Qed.

Lemma functor_fmap_preserves_inverse_right :
  forall {T U} (f : T -> U) (g : U -> T),
    (forall u : U, f (g u) = u) ->
    forall x : F U, fmap f (fmap g x) = x.
Proof.
  intros T U f g Hinv x.
  rewrite functor_fmap_fusion.
  transitivity (fmap id x).
  - apply functor_fmap_pointwise_eq.
    exact Hinv.
  - apply fmap_id.
Qed.

Lemma functor_fmap_preserves_inverse_left_function :
  forall {T U} (f : T -> U) (g : U -> T),
    (forall t : T, g (f t) = t) ->
    compose (fmap g) (fmap f) = (fun x : F T => x).
Proof.
  intros T U f g Hinv.
  apply functional_extensionality.
  intro x.
  change (fmap g (fmap f x) = x).
  apply functor_fmap_preserves_inverse_left.
  exact Hinv.
Qed.

Lemma functor_fmap_preserves_inverse_right_function :
  forall {T U} (f : T -> U) (g : U -> T),
    (forall u : U, f (g u) = u) ->
    compose (fmap f) (fmap g) = (fun x : F U => x).
Proof.
  intros T U f g Hinv.
  apply functional_extensionality.
  intro x.
  change (fmap f (fmap g x) = x).
  apply functor_fmap_preserves_inverse_right.
  exact Hinv.
Qed.


(* Extracted target lemma. *)
Theorem functor_fmap_preserves_isomorphism_function :
  forall {T U} (f : T -> U) (g : U -> T),
    (forall t : T, g (f t) = t) ->
    (forall u : U, f (g u) = u) ->
    compose (fmap g) (fmap f) = (fun x : F T => x) /\
    compose (fmap f) (fmap g) = (fun x : F U => x).
Proof.
  intros T U f g Hleft Hright.
  split.
  - apply functor_fmap_preserves_inverse_left_function.
    exact Hleft.
  - apply functor_fmap_preserves_inverse_right_function.
    exact Hright.
Qed.

End FunctorLawFacts.
End CoqLoad_26453e29885b.
