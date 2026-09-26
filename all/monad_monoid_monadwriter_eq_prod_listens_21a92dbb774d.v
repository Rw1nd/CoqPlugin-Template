(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_67_theories_Structures_MonadWriter.v
   Target lemma: listens_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_21a92dbb774d.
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
Lemma listens_eq :
    forall A B (f : S -> B) (c1 c2 : m A),
      c1 = c2 ->
      listens f c1 = listens f c2.
  Proof.
    intros A B f c1 c2 H.
    subst.
    reflexivity.
  Qed.

End BasicLemmas.
End CoqLoad_21a92dbb774d.
