(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_20_theories_Structures_Applicative.v
   Target lemma: liftA_extensional
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_af7e1c1f8804.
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
Lemma liftA_extensional :
    forall (A B : Type) (f g : A -> B) (tx : T A),
      (forall a : A, f a = g a) ->
      liftA f tx = liftA g tx.
  Proof.
    intros A B f g tx Hfg.
    assert (f = g) as Hfg'.
    {
      apply functional_extensionality.
      exact Hfg.
    }
    subst.
    reflexivity.
  Qed.

End Applicative_Generic_Properties.
End CoqLoad_af7e1c1f8804.
