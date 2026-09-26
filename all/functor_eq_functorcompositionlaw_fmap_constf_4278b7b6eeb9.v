(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_14_theories_Structures_Functor.v
   Target lemma: fmap_const_after_const_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4278b7b6eeb9.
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

Lemma comp_const :
  forall A B C (c : B) (d : C),
    @comp A B C (constf (A:=B) d) (constf (A:=A) c) = constf (A:=A) d.
Proof.
  intros A B C c d.
  apply function_eq_of_pointwise_eq.
  intro x.
  reflexivity.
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

Lemma fmap_const_after_const :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorCompositionLaw F HF ->
    forall A B C (c : B) (d : C),
      comp (@fmap F HF B C (constf d)) (@fmap F HF A B (constf c)) =
      @fmap F HF A C (constf d).
Proof.
  intros F HF HComp A B C c d.
  rewrite (fmap_comp_eq F HF HComp A B C (constf c) (constf d)).
  rewrite (comp_const A B C c d).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma fmap_const_after_const_pointwise :
  forall (F : Type -> Type) (HF : Functor F),
    FunctorCompositionLaw F HF ->
    forall A B C (c : B) (d : C) (x : F A),
      @fmap F HF B C (constf d) (@fmap F HF A B (constf c) x) =
      @fmap F HF A C (constf d) x.
Proof.
  intros F HF HComp A B C c d x.
  pose proof
    (f_equal (fun k : F A -> F C => k x)
             (fmap_const_after_const F HF HComp A B C c d)) as Hx.
  cbn in Hx.
  exact Hx.
Qed.

End CoqLoad_4278b7b6eeb9.
