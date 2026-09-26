(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_14_theories_Structures_Functor.v
   Target lemma: fmap_preserves_ID
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_37fc7c814dd8.
Require Import ExtLib.Core.Any.

Require Import Coq.Logic.FunctionalExtensionality.

Definition ID@{d} {T : Type@{d}} (f : T -> T) : Prop := forall x : T, f x = x.

Class Functor@{d c} (F : Type@{d} -> Type@{c}) : Type :=
{
  fmap : forall {A B : Type@{d}}, (A -> B) -> F A -> F B
}.

Definition comp {A B C : Type} (g : B -> C) (f : A -> B) : A -> C :=
  fun x => g (f x).

Definition constf {A B : Type} (b : B) : A -> B :=
  fun _ => b.

Definition LeftInverse {A B : Type} (g : B -> A) (f : A -> B) : Prop :=
  forall x : A, g (f x) = x.

Definition RightInverse {A B : Type} (g : B -> A) (f : A -> B) : Prop :=
  forall y : B, f (g y) = y.

Definition Idempotent {A : Type} (f : A -> A) : Prop :=
  forall x : A, f (f x) = f x.

Definition FunctorIdentityLaw@{d c}
  (F : Type@{d} -> Type@{c}) (HF : Functor F) : Prop :=
  forall (A : Type@{d}) (x : F A),
    @fmap F HF A A (fun y : A => y) x = x.

Definition FunctorCompositionLaw@{d c}
  (F : Type@{d} -> Type@{c}) (HF : Functor F) : Prop :=
  forall (A B C : Type@{d}) (f : A -> B) (g : B -> C) (x : F A),
    @fmap F HF B C g (@fmap F HF A B f x) = @fmap F HF A C (comp g f) x.

Lemma function_eq_of_pointwise_eq :
  forall A B (f g : A -> B),
    (forall x : A, f x = g x) ->
    f = g.
Proof.
  intros A B f g H.
  apply functional_extensionality.
  intro x.
  apply H.
Qed.

Lemma ID_refl :
  forall T,
    ID (fun x : T => x).
Proof.
  intros T x.
  reflexivity.
Qed.

Lemma eq_identity_to_ID :
  forall T (f : T -> T),
    f = (fun x : T => x) ->
    ID f.
Proof.
  intros T f H.
  rewrite H.
  apply ID_refl.
Qed.

Lemma ID_to_eq :
  forall T (f : T -> T),
    ID f ->
    f = (fun x : T => x).
Proof.
  intros T f H.
  apply function_eq_of_pointwise_eq.
  intro x.
  apply H.
Qed.

Lemma fmap_congr :
  forall (F : Type -> Type) (HF : Functor F) A B (f g : A -> B),
    f = g ->
    @fmap F HF A B f = @fmap F HF A B g.
Proof.
  intros F HF A B f g H.
  subst g.
  reflexivity.
Qed.

Lemma fmap_respects_pointwise_equality :
  forall (F : Type -> Type) (HF : Functor F) A B (f g : A -> B),
    (forall x : A, f x = g x) ->
    @fmap F HF A B f = @fmap F HF A B g.
Proof.
  intros F HF A B f g Hfg.
  apply fmap_congr.
  apply function_eq_of_pointwise_eq.
  exact Hfg.
Qed.

Lemma fmap_identity_is_ID :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorIdentityLaw F HF ->
    forall A, ID (@fmap F HF A A (fun y : A => y)).
Proof.
  intros F HF HId A.
  unfold ID.
  intro x.
  apply (HId A x).
Qed.

Lemma fmap_identity_eq :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorIdentityLaw F HF ->
    forall A,
      @fmap F HF A A (fun y : A => y) = (fun x : F A => x).
Proof.
  intros F HF HId A.
  apply ID_to_eq.
  apply (fmap_identity_is_ID F HF HId A).
Qed.

Lemma fmap_of_ID_eq_identity :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorIdentityLaw F HF ->
    forall A (f : A -> A),
      ID f ->
      @fmap F HF A A f = (fun x : F A => x).
Proof.
  intros F HF HId A f Hf.
  rewrite (fmap_respects_pointwise_equality F HF A A f (fun x : A => x) Hf).
  apply (fmap_identity_eq F HF HId A).
Qed.


(* Extracted target lemma. *)
Lemma fmap_preserves_ID :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorIdentityLaw F HF ->
    forall A (f : A -> A),
      ID f ->
      ID (@fmap F HF A A f).
Proof.
  intros F HF HId A f Hf.
  apply eq_identity_to_ID.
  apply (fmap_of_ID_eq_identity F HF HId A f Hf).
Qed.

End CoqLoad_37fc7c814dd8.
