(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_68_theories_Structures_Monad.v
   Target lemma: apM_composition
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_29e028fcd0e3.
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

Lemma apM_ret_left {A B : Type@{d}} (f : A -> B) (mx : m A) :
  apM (ret f) mx = liftM f mx.
Proof.
  unfold apM.
  rewrite lawful_monad_left_identity.
  reflexivity.
Qed.

Lemma liftM3_via_apM {A B C D : Type@{d}}
      (f : A -> B -> C -> D) (mx : m A) (my : m B) (mz : m C) :
  liftM3 f mx my mz = apM (apM (liftM f mx) my) mz.
Proof.
  unfold liftM3, liftM2, apM, liftM.
  rewrite lawful_monad_associativity.
  rewrite lawful_monad_associativity.
  apply bind_ext.
  intro x.
  rewrite lawful_monad_left_identity.
  rewrite lawful_monad_associativity.
  apply bind_ext.
  intro y.
  rewrite lawful_monad_left_identity.
  reflexivity.
Qed.

Lemma apM_apM_as_liftM3 {A B C : Type@{d}}
      (u : m (B -> C)) (v : m (A -> B)) (w : m A) :
  apM u (apM v w) = liftM3 (fun f g x => f (g x)) u v w.
Proof.
  unfold apM, liftM3, liftM2, liftM.
  apply bind_ext.
  intro f.
  rewrite lawful_monad_associativity.
  apply bind_ext.
  intro g.
  rewrite lawful_monad_associativity.
  apply bind_ext.
  intro x.
  rewrite lawful_monad_left_identity.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma apM_composition {A B C : Type@{d}}
      (u : m (B -> C)) (v : m (A -> B)) (w : m A) :
  apM (apM (apM (ret (fun (f : B -> C) (g : A -> B) (x : A) => f (g x))) u) v) w =
  apM u (apM v w).
Proof.
  rewrite apM_ret_left.
  rewrite <- liftM3_via_apM.
  symmetry.
  apply apM_apM_as_liftM3.
Qed.

End MonadTheory.
End CoqLoad_29e028fcd0e3.
