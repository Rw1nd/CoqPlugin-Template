(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_67_theories_Structures_MonadWriter.v
   Target lemma: listens_extensional
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b0757ac11244.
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
Lemma listens_extensional :
    forall A B (f g : S -> B) (c : m A),
      (forall s : S, f s = g s) ->
      listens f c = listens g c.
  Proof.
    intros A B f g c H.
    unfold listens.
    assert
      (Heq :
         (fun x : (A * S)%type => (fst x, f (snd x))) =
         (fun x : (A * S)%type => (fst x, g (snd x)))).
    {
      extensionality x.
      destruct x as [a s].
      simpl.
      rewrite H.
      reflexivity.
    }
    now rewrite Heq.
  Qed.

End BasicLemmas.
End CoqLoad_b0757ac11244.
