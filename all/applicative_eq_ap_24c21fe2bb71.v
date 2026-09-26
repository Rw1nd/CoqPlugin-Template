(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_20_theories_Structures_Applicative.v
   Target lemma: ap_congruence
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_24c21fe2bb71.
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
Lemma ap_congruence :
    forall (A B : Type) (tf tf' : T (A -> B)) (tx tx' : T A),
      tf = tf' ->
      tx = tx' ->
      tf <*> tx = tf' <*> tx'.
  Proof.
    intros A B tf tf' tx tx' H1 H2.
    subst.
    reflexivity.
  Qed.

End Applicative_Generic_Properties.
End CoqLoad_24c21fe2bb71.
