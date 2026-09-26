(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_20_theories_Structures_Applicative.v
   Target lemma: liftA2_extensional
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cb4617ca942a.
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
Lemma liftA2_extensional :
    forall (A B C : Type) (f g : A -> B -> C) (tx : T A) (ty : T B),
      (forall a : A, forall b : B, f a b = g a b) ->
      liftA2 f tx ty = liftA2 g tx ty.
  Proof.
    intros A B C f g tx ty Hfg.
    assert (f = g) as Hfg'.
    {
      apply functional_extensionality.
      intro a.
      apply functional_extensionality.
      intro b.
      exact (Hfg a b).
    }
    subst.
    reflexivity.
  Qed.

End Applicative_Generic_Properties.
End CoqLoad_cb4617ca942a.
