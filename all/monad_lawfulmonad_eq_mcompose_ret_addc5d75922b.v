(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_68_theories_Structures_Monad.v
   Target lemma: mcompose_ret_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_addc5d75922b.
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

Lemma mcompose_ret_r_pointwise {A B : Type@{d}} (f : A -> m B) (x : A) :
  mcompose f (fun y => ret y) x = f x.
Proof.
  unfold mcompose.
  apply lawful_monad_right_identity.
Qed.


(* Extracted target lemma. *)
Lemma mcompose_ret_r {A B : Type@{d}} (f : A -> m B) :
  mcompose f (fun y => ret y) = f.
Proof.
  apply functional_extensionality.
  intro x.
  apply mcompose_ret_r_pointwise.
Qed.

End MonadTheory.
End CoqLoad_addc5d75922b.
