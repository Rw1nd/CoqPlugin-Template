(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_20_theories_Structures_Applicative.v
   Target lemma: liftA2_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2de037131f17.
From ExtLib Require Import
     Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Class Applicative (T : Type -> Type) : Type :=
{
  pure : forall {A : Type}, A -> T A;
  ap : forall {A B : Type}, T (A -> B) -> T A -> T B
}.

Infix "<*>" := ap (at level 62, left associativity).

Definition liftA {T : Type -> Type} `{Applicative T} {A B : Type} (f : A -> B) (tx : T A) : T B :=
  pure f <*> tx.

Definition liftA2 {T : Type -> Type} `{Applicative T} {A B C : Type} (f : A -> B -> C) (tx : T A) (ty : T B) : T C :=
  liftA f tx <*> ty.

Section Applicative_Generic_Properties.

Context {T : Type -> Type}.

Context {AT : Applicative T}.


(* Extracted target lemma. *)
Lemma liftA2_unfold :
    forall (A B C : Type) (f : A -> B -> C) (tx : T A) (ty : T B),
      liftA2 f tx ty = liftA f tx <*> ty.
  Proof.
    reflexivity.
  Qed.

End Applicative_Generic_Properties.
End CoqLoad_2de037131f17.
