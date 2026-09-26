(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_57_theories_Structures_Traversable.v
   Target lemma: mapT_pure_law_from_forT
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e21a5516ccb5.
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

Lemma forT_unfold
  {T} {Tr : Traversable T}
  {F} {Ap : Applicative F}
  {A B} (x : T A) (f : A -> F B) :
  forT x f = mapT f x.
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Theorem mapT_pure_law_from_forT
  {T} {Tr : Traversable T}
  {F} {Ap : Applicative F}
  (Hpure :
     forall {A} (x : T A),
       forT (T:=T) (Tr:=Tr) (F:=F) (Ap:=Ap) (A:=A) (B:=A) x
         (fun a : A => pure a) = pure x) :
  forall {A} (x : T A),
    mapT (F:=F) (Ap:=Ap) (A:=A) (B:=A)
      (fun a : A => pure a) x = pure x.
Proof.
  intros A x.
  pose proof (Hpure A x) as H0.
  rewrite
    (forT_unfold
       (F:=F) (Ap:=Ap) (A:=A) (B:=A) x (fun a => pure a))
    in H0.
  exact H0.
Qed.

End CoqLoad_e21a5516ccb5.
