(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_67_theories_Structures_MonadWriter.v
   Target lemma: writer_liftM_extensional
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f03d3cc54ef5.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.Monoid.

Require Import Coq.Logic.FunctionalExtensionality.

Set Implicit Arguments.

Class MonadWriter (T : Type) (M : Monoid T) (m : Type -> Type) : Type := {
  tell : T -> m unit;
  listen : forall {A : Type}, m A -> m (A * T)%type;
  pass : forall {A : Type}, m (A * (T -> T))%type -> m A
}.

Definition censor
  {m : Type -> Type}
  {S : Type}
  {Monad_m : Monad m}
  {Monoid_S : Monoid S}
  {Writer_m : @MonadWriter S Monoid_S m}
  {A : Type}
  (f : S -> S)
  (c : m A)
  : m A :=
  pass (liftM (fun x => (x, f)) c).

Definition listens
  {m : Type -> Type}
  {S : Type}
  {Monad_m : Monad m}
  {Monoid_S : Monoid S}
  {Writer_m : @MonadWriter S Monoid_S m}
  {A B : Type}
  (f : S -> B)
  (c : m A)
  : m (A * B)%type :=
  liftM (fun x => (fst x, f (snd x))) (listen c).

Section BasicLemmas.

Context {m : Type -> Type}.

Context {S : Type}.

Context {Monad_m : Monad m}.

Context {Monoid_S : Monoid S}.

Context {Writer_m : @MonadWriter S Monoid_S m}.


(* Extracted target lemma. *)
Lemma writer_liftM_extensional :
    forall A B (f g : A -> B) (x : m A),
      (forall a : A, f a = g a) ->
      liftM f x = liftM g x.
  Proof.
    intros A B f g x H.
    assert (Heq : f = g).
    {
      extensionality a.
      apply H.
    }
    subst.
    reflexivity.
  Qed.

End BasicLemmas.
End CoqLoad_f03d3cc54ef5.
