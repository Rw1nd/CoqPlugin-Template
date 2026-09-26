(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_68_theories_Structures_Monad.v
   Target lemma: apM_id
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dc5999fda0c6.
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

Lemma liftM_id {A : Type@{d}} (mx : m A) :
  liftM (fun x => x) mx = mx.
Proof.
  unfold liftM.
  apply lawful_monad_right_identity.
Qed.

Lemma apM_ret_left {A B : Type@{d}} (f : A -> B) (mx : m A) :
  apM (ret f) mx = liftM f mx.
Proof.
  unfold apM.
  rewrite lawful_monad_left_identity.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma apM_id {A : Type@{d}} (mx : m A) :
  apM (ret (fun x => x)) mx = mx.
Proof.
  rewrite apM_ret_left.
  apply liftM_id.
Qed.

End MonadTheory.
End CoqLoad_dc5999fda0c6.
