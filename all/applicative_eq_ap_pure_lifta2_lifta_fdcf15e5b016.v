(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_20_theories_Structures_Applicative.v
   Target lemma: liftA2_pure_left_eta
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fdcf15e5b016.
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

Section Applicative_Lawful_Properties.

Context {T : Type -> Type}.

Context {AT : Applicative T}.

Hypothesis app_identity :
    forall (A : Type) (v : T A),
      pure (fun x : A => x) <*> v = v.

Hypothesis app_composition :
    forall (A B C : Type)
           (u : T (B -> C)) (v : T (A -> B)) (w : T A),
      pure (fun (f : B -> C) (g : A -> B) (x : A) => f (g x)) <*> u <*> v <*> w =
      u <*> (v <*> w).

Hypothesis app_homomorphism :
    forall (A B : Type) (f : A -> B) (x : A),
      pure f <*> pure x = pure (f x).

Hypothesis app_interchange :
    forall (A B : Type) (u : T (A -> B)) (y : A),
      u <*> pure y = pure (fun f : A -> B => f y) <*> u.

Lemma liftA2_pure_left :
    forall (A B C : Type) (f : A -> B -> C) (x : A) (ty : T B),
      liftA2 f (pure x) ty = liftA (f x) ty.
  Proof.
    intros A B C f x ty.
    unfold liftA2, liftA.
    rewrite app_homomorphism.
    reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma liftA2_pure_left_eta :
    forall (A B C : Type) (f : A -> B -> C) (x : A) (ty : T B),
      liftA2 f (pure x) ty = liftA (fun b : B => f x b) ty.
  Proof.
    intros A B C f x ty.
    rewrite liftA2_pure_left.
    apply liftA_extensional.
    intro b.
    reflexivity.
  Qed.

End Applicative_Lawful_Properties.
End CoqLoad_fdcf15e5b016.
