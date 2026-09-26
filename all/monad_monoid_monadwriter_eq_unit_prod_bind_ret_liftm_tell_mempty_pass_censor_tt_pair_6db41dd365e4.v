(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_67_theories_Structures_MonadWriter.v
   Target lemma: censor_ret_preserving_mempty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6db41dd365e4.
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

End BasicLemmas.

Section WriterLaws.

Context {m : Type -> Type}.

Context {S : Type}.

Context `{Monad_m : Monad m}.

Context `{Monoid_S : Monoid S}.

Context `{Writer_m : @MonadWriter S Monoid_S m}.

Local Definition mempty : S := monoid_unit Monoid_S.

Local Definition mappend (x y : S) : S := monoid_plus Monoid_S x y.

Hypothesis bind_ret_law :
    forall A B (a : A) (k : A -> m B),
      bind (ret a) k = k a.

Hypothesis liftM_id_law :
    forall A (x : m A),
      liftM (fun a : A => a) x = x.

Hypothesis liftM_compose_law :
    forall A B C (f : A -> B) (g : B -> C) (x : m A),
      liftM g (liftM f x) = liftM (fun a : A => g (f a)) x.

Hypothesis liftM_ret_law :
    forall A B (f : A -> B) (a : A),
      @liftM m Monad_m A B f (@ret m Monad_m A a) = @ret m Monad_m B (f a).

Hypothesis tell_mempty_law :
    tell mempty = ret tt.

Hypothesis tell_tell_law :
    forall w1 w2 : S,
      bind (tell w1) (fun _ => tell w2) = tell (mappend w1 w2).

Hypothesis listen_ret_law :
    forall A (a : A),
      listen (ret a) = ret (a, mempty).

Hypothesis listen_fst_law :
    forall A (c : m A),
      liftM (@fst A S) (listen c) = c.

Hypothesis listen_liftM_law :
    forall A B (f : A -> B) (c : m A),
      listen (liftM f c) =
      liftM (fun x => (f (fst x), snd x)) (listen c).

Hypothesis pass_id_law :
    forall A (c : m A),
      pass (liftM (fun x => (x, fun s : S => s)) c) = c.

Hypothesis pass_ret_law :
    forall A (a : A) (f : S -> S),
      pass (ret (a, f)) = bind (tell (f mempty)) (fun _ => ret a).

Hypothesis pass_natural_law :
    forall A B (h : A -> B) (c : m (A * (S -> S))%type),
      pass (liftM (fun x => (h (fst x), snd x)) c) = liftM h (pass c).

Hypothesis listen_censor_law :
    forall A (f : S -> S) (c : m A),
      listen (censor f c) =
      liftM (fun x => (fst x, f (snd x))) (listen c).

Theorem censor_ret :
    forall A (a : A) (f : S -> S),
      censor f (ret a) = bind (tell (f mempty)) (fun _ => ret a).
  Proof.
    intros A a f.
    unfold censor.
    rewrite liftM_ret_law.
    apply pass_ret_law.
  Qed.


(* Extracted target lemma. *)
Theorem censor_ret_preserving_mempty :
    forall A (a : A) (f : S -> S),
      f mempty = mempty ->
      censor f (ret a) = ret a.
  Proof.
    intros A a f H.
    rewrite censor_ret.
    rewrite H.
    rewrite tell_mempty_law.
    rewrite bind_ret_law.
    reflexivity.
  Qed.

End WriterLaws.
End CoqLoad_6db41dd365e4.
