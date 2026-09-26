(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_14_theories_Structures_Functor.v
   Target lemma: fmap_preserves_idempotence
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9b54662d4b27.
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

Lemma Idempotent_comp_eq :
  forall A (f : A -> A),
    Idempotent f ->
    comp f f = f.
Proof.
  intros A f H.
  apply function_eq_of_pointwise_eq.
  intro x.
  unfold comp.
  apply H.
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

Lemma fmap_idempotent_eq :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorCompositionLaw F HF ->
    forall A (f : A -> A),
      Idempotent f ->
      comp (@fmap F HF A A f) (@fmap F HF A A f) = @fmap F HF A A f.
Proof.
  intros F HF HComp A f Hidem.
  rewrite (fmap_comp_eq F HF HComp A A A f f).
  rewrite (Idempotent_comp_eq A f Hidem).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma fmap_preserves_idempotence :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorCompositionLaw F HF ->
    forall A (f : A -> A),
      Idempotent f ->
      Idempotent (@fmap F HF A A f).
Proof.
  intros F HF HComp A f Hidem x.
  pose proof
    (f_equal (fun k : F A -> F A => k x)
             (fmap_idempotent_eq F HF HComp A f Hidem)) as Hx.
  cbn in Hx.
  exact Hx.
Qed.

End CoqLoad_9b54662d4b27.
