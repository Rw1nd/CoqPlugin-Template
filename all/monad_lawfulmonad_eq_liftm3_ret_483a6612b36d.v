(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_68_theories_Structures_Monad.v
   Target lemma: liftM3_ret_ret_ret
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_483a6612b36d.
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


(* Extracted target lemma. *)
Lemma liftM3_ret_ret_ret {A B C D : Type@{d}}
      (f : A -> B -> C -> D) (x : A) (y : B) (z : C) :
  liftM3 f (ret x : m A) (ret y : m B) (ret z : m C) = (ret (f x y z) : m D).
Proof.
  unfold liftM3, liftM2, liftM.
  repeat rewrite lawful_monad_left_identity.
  reflexivity.
Qed.

End MonadTheory.
End CoqLoad_483a6612b36d.
