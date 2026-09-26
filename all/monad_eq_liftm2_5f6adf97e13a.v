(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_68_theories_Structures_Monad.v
   Target lemma: liftM2_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5f6adf97e13a.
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

Lemma bind_ext {A B : Type@{d}} (mx : m A) (f g : A -> m B) :
  (forall x : A, f x = g x) ->
  bind mx f = bind mx g.
Proof.
  intro Hfg.
  f_equal.
  apply functional_extensionality.
  exact Hfg.
Qed.


(* Extracted target lemma. *)
Lemma liftM2_ext {A B C : Type@{d}} (f g : A -> B -> C) (mx : m A) (my : m B) :
  (forall x : A, forall y : B, f x y = g x y) ->
  liftM2 f mx my = liftM2 g mx my.
Proof.
  intro Hfg.
  unfold liftM2, liftM.
  apply bind_ext.
  intro x.
  apply bind_ext.
  intro y.
  f_equal.
  apply Hfg.
Qed.

End MonadTheory.
End CoqLoad_5f6adf97e13a.
