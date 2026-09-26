(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_68_theories_Structures_Monad.v
   Target lemma: mcompose_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a885d6b13f8b.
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

Lemma mcompose_ext_pointwise {A B C : Type@{d}}
      (f g : A -> m B) (h k : B -> m C) :
  (forall x : A, f x = g x) ->
  (forall y : B, h y = k y) ->
  forall x : A, mcompose f h x = mcompose g k x.
Proof.
  intros Hfg Hhk x.
  unfold mcompose.
  rewrite (Hfg x).
  apply bind_ext.
  intro y.
  apply Hhk.
Qed.


(* Extracted target lemma. *)
Lemma mcompose_ext {A B C : Type@{d}}
      (f g : A -> m B) (h k : B -> m C) :
  (forall x : A, f x = g x) ->
  (forall y : B, h y = k y) ->
  mcompose f h = mcompose g k.
Proof.
  intros Hfg Hhk.
  apply functional_extensionality.
  intro x.
  apply mcompose_ext_pointwise; assumption.
Qed.

End MonadTheory.
End CoqLoad_a885d6b13f8b.
