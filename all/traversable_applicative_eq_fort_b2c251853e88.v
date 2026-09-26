(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_57_theories_Structures_Traversable.v
   Target lemma: forT_respects_function_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b2c251853e88.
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


(* Extracted target lemma. *)
Lemma forT_respects_function_eq
  {T} {Tr : Traversable T}
  {F} {Ap : Applicative F}
  {A B} (x : T A) (f g : A -> F B) :
  f = g ->
  forT x f = forT x g.
Proof.
  intros ->.
  reflexivity.
Qed.

End CoqLoad_b2c251853e88.
