(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_57_theories_Structures_Traversable.v
   Target lemma: sequence_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c7d81c538454.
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
Lemma sequence_unfold
  {T} {Tr : Traversable T}
  {F} {Ap : Applicative F}
  {A} (x : T (F A)) :
  sequence x = mapT (@id (F A)) x.
Proof.
  reflexivity.
Qed.

End CoqLoad_c7d81c538454.
