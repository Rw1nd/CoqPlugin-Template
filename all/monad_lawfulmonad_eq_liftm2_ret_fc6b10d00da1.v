(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_68_theories_Structures_Monad.v
   Target lemma: liftM2_ret_ret
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fc6b10d00da1.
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
Lemma liftM2_ret_ret {A B C : Type@{d}} (f : A -> B -> C) (x : A) (y : B) :
  liftM2 f (ret x : m A) (ret y : m B) = (ret (f x y) : m C).
Proof.
  unfold liftM2, liftM.
  rewrite lawful_monad_left_identity.
  rewrite lawful_monad_left_identity.
  reflexivity.
Qed.

End MonadTheory.
End CoqLoad_fc6b10d00da1.
