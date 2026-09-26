(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_68_theories_Structures_Monad.v
   Target lemma: mcompose_pure_l
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_034414872e4d.
Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.Applicative.

(* MonadBaseNotation exports were generated but the referenced module is not
   available in this environment; notations in this file use explicit names,
   so the exports are unnecessary for compilation. *)

Require Import ExtLib.Structures.Monad.

Require Import Coq.Logic.FunctionalExtensionality.

Class LawfulMonad@{d c} {m : Type@{d} -> Type@{c}} `{Monad m} : Prop :=
{
  lawful_monad_left_identity :
    forall {A B : Type@{d}} (x : A) (f : A -> m B),
      bind (ret x) f = f x;
  lawful_monad_right_identity :
    forall {A : Type@{d}} (mx : m A),
      bind mx (fun x => ret x) = mx;
  lawful_monad_associativity :
    forall {A B C : Type@{d}} (mx : m A) (f : A -> m B) (g : B -> m C),
      bind (bind mx f) g = bind mx (fun x => bind (f x) g)
}.

Section MonadTheory.

Universe d c.

Context {m : Type@{d} -> Type@{c}} `{Monad m} `{LawfulMonad m}.

Lemma mcompose_pure_l_pointwise {A B C : Type@{d}}
      (p : A -> B) (g : B -> m C) (x : A) :
  mcompose (fun y => ret (p y)) g x = g (p x).
Proof.
  unfold mcompose.
  apply lawful_monad_left_identity.
Qed.


(* Extracted target lemma. *)
Lemma mcompose_pure_l {A B C : Type@{d}}
      (p : A -> B) (g : B -> m C) :
  mcompose (fun y => ret (p y)) g = (fun x => g (p x)).
Proof.
  apply functional_extensionality.
  intro x.
  apply mcompose_pure_l_pointwise.
Qed.

End MonadTheory.
End CoqLoad_034414872e4d.
