(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_57_theories_Structures_Traversable.v
   Target lemma: forT_extensional
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8e69c9e99cbd.
Require Import ExtLib.Structures.Applicative.

Require Import Coq.Logic.FunctionalExtensionality.

Set Universe Polymorphism.

Class Traversable@{d r} (T : Type@{d} -> Type@{r}) : Type :=
{
  mapT :
    forall {F : Type@{d} -> Type@{r}} {Ap : Applicative@{d r} F}
      {A B : Type@{d}},
      (A -> F B) -> T A -> F (T B)
}.

Definition forT@{d r} {T : Type@{d} -> Type@{r}} {Tr : Traversable T}
  {F : Type@{d} -> Type@{r}} {Ap : Applicative F}
  {A B : Type@{d}} (aT : T A) (f : A -> F B) : F (T B) :=
  mapT f aT.

Definition sequence@{d r} {T : Type@{d} -> Type@{r}}
  {Tr : Traversable T} {F : Type@{d} -> Type@{r}}
  {Ap : Applicative F} {A : Type@{d}} : T (F A) -> F (T A) :=
  mapT (@id (F A)).

Lemma mapT_extensional
  {T} {Tr : Traversable T}
  {F} {Ap : Applicative F}
  {A B} (x : T A) (f g : A -> F B) :
  (forall a : A, f a = g a) ->
  mapT f x = mapT g x.
Proof.
  intro Hfg.
  assert (f = g) as ->.
  {
    apply functional_extensionality.
    exact Hfg.
  }
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma forT_extensional
  {T} {Tr : Traversable T}
  {F} {Ap : Applicative F}
  {A B} (x : T A) (f g : A -> F B) :
  (forall a : A, f a = g a) ->
  forT x f = forT x g.
Proof.
  intro Hfg.
  unfold forT.
  apply mapT_extensional.
  exact Hfg.
Qed.

End CoqLoad_8e69c9e99cbd.
