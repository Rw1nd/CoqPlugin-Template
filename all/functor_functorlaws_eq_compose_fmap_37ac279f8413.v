(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_preserves_commutation_function
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_37ac279f8413.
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

Lemma functor_fmap_preserves_compose_eq :
  forall {T U V} (f1 f2 : T -> U) (g1 g2 : U -> V) (x : F T),
    compose g1 f1 = compose g2 f2 ->
    fmap g1 (fmap f1 x) = fmap g2 (fmap f2 x).
Proof.
  intros T U V f1 f2 g1 g2 x H.
  rewrite functor_fmap_fusion.
  rewrite functor_fmap_fusion.
  apply functor_fmap_function_eq.
  exact H.
Qed.

Lemma functor_fmap_preserves_pointwise_compose_eq :
  forall {T U V} (f1 f2 : T -> U) (g1 g2 : U -> V) (x : F T),
    (forall t : T, g1 (f1 t) = g2 (f2 t)) ->
    fmap g1 (fmap f1 x) = fmap g2 (fmap f2 x).
Proof.
  intros T U V f1 f2 g1 g2 x H.
  apply functor_fmap_preserves_compose_eq.
  apply functional_extensionality.
  exact H.
Qed.

Lemma functor_fmap_preserves_commutation :
  forall {T} (f g : T -> T),
    (forall t : T, g (f t) = f (g t)) ->
    forall x : F T, fmap g (fmap f x) = fmap f (fmap g x).
Proof.
  intros T f g Hcomm x.
  apply functor_fmap_preserves_pointwise_compose_eq.
  exact Hcomm.
Qed.


(* Extracted target lemma. *)
Lemma functor_fmap_preserves_commutation_function :
  forall {T} (f g : T -> T),
    (forall t : T, g (f t) = f (g t)) ->
    compose (@fmap F Functor_F T T g) (@fmap F Functor_F T T f) =
    compose (@fmap F Functor_F T T f) (@fmap F Functor_F T T g).
Proof.
  intros T f g Hcomm.
  apply functional_extensionality.
  intro x.
  change (@fmap F Functor_F T T g (@fmap F Functor_F T T f x) =
          @fmap F Functor_F T T f (@fmap F Functor_F T T g x)).
  apply functor_fmap_preserves_commutation.
  exact Hcomm.
Qed.

End FunctorLawFacts.
End CoqLoad_37ac279f8413.
