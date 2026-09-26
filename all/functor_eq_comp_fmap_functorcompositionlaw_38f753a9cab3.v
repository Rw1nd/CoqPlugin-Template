(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_14_theories_Structures_Functor.v
   Target lemma: FunctorComposition_from_function
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_38f753a9cab3.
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
Lemma FunctorComposition_from_function :
  forall (F : Type -> Type) (HF : Functor F),
    (forall A B C (f : A -> B) (g : B -> C),
        comp (@fmap F HF B C g) (@fmap F HF A B f) =
        @fmap F HF A C (comp g f)) ->
    FunctorCompositionLaw F HF.
Proof.
  intros F HF H A B C f g x.
  pose proof
    (f_equal (fun k : F A -> F C => k x) (H A B C f g)) as Hx.
  cbn in Hx.
  exact Hx.
Qed.

End CoqLoad_38f753a9cab3.
