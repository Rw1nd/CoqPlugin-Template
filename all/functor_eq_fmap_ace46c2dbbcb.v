(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_14_theories_Structures_Functor.v
   Target lemma: fmap_pointwise_equality
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ace46c2dbbcb.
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


(* Extracted target lemma. *)
Lemma fmap_pointwise_equality :
  forall (F : Type -> Type) (HF : Functor F) A B (f g : A -> B),
    (forall x : A, f x = g x) ->
    forall y : F A, @fmap F HF A B f y = @fmap F HF A B g y.
Proof.
  intros F HF A B f g Hfg y.
  pose proof
    (f_equal (fun k : F A -> F B => k y)
             (fmap_respects_pointwise_equality F HF A B f g Hfg)) as Hy.
  exact Hy.
Qed.

End CoqLoad_ace46c2dbbcb.
