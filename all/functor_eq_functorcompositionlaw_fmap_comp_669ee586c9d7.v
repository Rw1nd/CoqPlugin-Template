(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_14_theories_Structures_Functor.v
   Target lemma: fmap_comp_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_669ee586c9d7.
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


(* Extracted target lemma. *)
Lemma fmap_comp_pointwise :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorCompositionLaw F HF ->
    forall A B C (f : A -> B) (g : B -> C) (x : F A),
      @fmap F HF B C g (@fmap F HF A B f x) = @fmap F HF A C (comp g f) x.
Proof.
  intros F HF HComp A B C f g x.
  apply (HComp A B C f g x).
Qed.

End CoqLoad_669ee586c9d7.
