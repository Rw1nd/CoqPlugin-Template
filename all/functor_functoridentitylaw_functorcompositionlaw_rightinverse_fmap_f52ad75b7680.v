(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_14_theories_Structures_Functor.v
   Target lemma: fmap_preserves_right_inverse
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f52ad75b7680.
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

Lemma RightInverse_comp_eq :
  forall A B (g : B -> A) (f : A -> B),
    RightInverse g f ->
    comp f g = (fun y : B => y).
Proof.
  intros A B g f H.
  apply function_eq_of_pointwise_eq.
  intro y.
  unfold comp.
  apply H.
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

Lemma fmap_comp_eq :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorCompositionLaw F HF ->
    forall A B C (f : A -> B) (g : B -> C),
      comp (@fmap F HF B C g) (@fmap F HF A B f) =
      @fmap F HF A C (comp g f).
Proof.
  intros F HF HComp A B C f g.
  apply function_eq_of_pointwise_eq.
  intro x.
  apply (HComp A B C f g x).
Qed.

Lemma fmap_right_inverse_eq_identity :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorIdentityLaw F HF ->
    FunctorCompositionLaw F HF ->
    forall A B (f : A -> B) (g : B -> A),
      RightInverse g f ->
      comp (@fmap F HF A B f) (@fmap F HF B A g) = (fun x : F B => x).
Proof.
  intros F HF HId HComp A B f g Hinv.
  rewrite (fmap_comp_eq F HF HComp B A B g f).
  rewrite (RightInverse_comp_eq A B g f Hinv).
  apply (fmap_identity_eq F HF HId B).
Qed.


(* Extracted target lemma. *)
Lemma fmap_preserves_right_inverse :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorIdentityLaw F HF ->
    FunctorCompositionLaw F HF ->
    forall A B (f : A -> B) (g : B -> A),
      RightInverse g f ->
      RightInverse (@fmap F HF B A g) (@fmap F HF A B f).
Proof.
  intros F HF HId HComp A B f g Hinv x.
  pose proof
    (f_equal (fun k : F B -> F B => k x)
             (fmap_right_inverse_eq_identity F HF HId HComp A B f g Hinv)) as Hx.
  cbn in Hx.
  exact Hx.
Qed.

End CoqLoad_f52ad75b7680.
