(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_14_theories_Structures_Functor.v
   Target lemma: fmap_triple_comp_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4b4b42eafc88.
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

Lemma comp_assoc :
  forall A B C D (h : C -> D) (g : B -> C) (f : A -> B),
    comp h (comp g f) = comp (comp h g) f.
Proof.
  intros A B C D h g f.
  apply function_eq_of_pointwise_eq.
  intro x.
  reflexivity.
Qed.

Lemma fmap_triple_comp :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorCompositionLaw F HF ->
    forall A B C D (f : A -> B) (g : B -> C) (h : C -> D) (x : F A),
      @fmap F HF C D h (@fmap F HF B C g (@fmap F HF A B f x)) =
      @fmap F HF A D (comp h (comp g f)) x.
Proof.
  intros F HF HComp A B C D f g h x.
  rewrite (HComp B C D g h (@fmap F HF A B f x)).
  rewrite (HComp A B D f (comp h g) x).
  rewrite <- (comp_assoc A B C D h g f).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma fmap_triple_comp_eq :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorCompositionLaw F HF ->
    forall A B C D (f : A -> B) (g : B -> C) (h : C -> D),
      comp (@fmap F HF C D h)
           (comp (@fmap F HF B C g) (@fmap F HF A B f)) =
      @fmap F HF A D (comp h (comp g f)).
Proof.
  intros F HF HComp A B C D f g h.
  apply function_eq_of_pointwise_eq.
  intro x.
  cbn.
  apply (fmap_triple_comp F HF HComp A B C D f g h x).
Qed.

End CoqLoad_4b4b42eafc88.
