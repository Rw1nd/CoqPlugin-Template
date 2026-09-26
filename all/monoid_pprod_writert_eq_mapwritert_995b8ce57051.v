(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_61_theories_Data_Monads_WriterMonad.v
   Target lemma: mapWriterT_compose
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_995b8ce57051.
Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Data.PPair.

Require Import ExtLib.Data.Monads.IdentityMonad.

Require Import Coq.Program.Basics.

Set Implicit Arguments.

Generalizable All Variables.

Record writerT {S : Type} (Monoid_S : Monoid S) (m : Type -> Type) (t : Type) : Type :=
  mkWriterT { runWriterT : m (pprod t S) }.

Definition writer {W : Type} (Monoid_W : Monoid W) : Type -> Type :=
  writerT Monoid_W ident.

Definition mapWriterT
  {W W' A B : Type}
  {m n : Type -> Type}
  (Monoid_W : Monoid W)
  (Monoid_W' : Monoid W')
  (f : m (pprod A W) -> n (pprod B W')) :
  writerT Monoid_W m A -> writerT Monoid_W' n B :=
  fun c =>
    mkWriterT Monoid_W' n B (f (runWriterT c)).

Definition mapWriter
  {W W' A B : Type}
  (Monoid_W : Monoid W)
  (Monoid_W' : Monoid W')
  (f : pprod A W -> pprod B W') :
  writer Monoid_W A -> writer Monoid_W' B :=
  fun c =>
    mkWriterT Monoid_W' ident B
      (mkIdent (f (unIdent (runWriterT c)))).

Definition castWriterT
  {W A : Type}
  {m : Type -> Type}
  (Monoid_W : Monoid W)
  (Monoid_W' : Monoid W) :
  writerT Monoid_W m A -> writerT Monoid_W' m A :=
  fun c => mkWriterT Monoid_W' m A (runWriterT c).

Definition runWriter
  {W A : Type}
  (Monoid_W : Monoid W) :
  writer Monoid_W A -> pprod A W :=
  fun c => unIdent (runWriterT c).

Definition evalWriterT
  {m : Type -> Type}
  `{Monad m}
  {S : Type}
  (Monoid_S : Monoid S)
  {T : Type}
  (c : writerT Monoid_S m T) : m T :=
  bind (runWriterT c) (fun x => ret (pfst x)).

Definition execWriterT
  {m : Type -> Type}
  `{Monad m}
  {S : Type}
  (Monoid_S : Monoid S)
  {T : Type}
  (c : writerT Monoid_S m T) : m S :=
  bind (runWriterT c) (fun x => ret (psnd x)).

Definition castWriter
  {W A : Type}
  (Monoid_W : Monoid W)
  (Monoid_W' : Monoid W) :
  writer Monoid_W A -> writer Monoid_W' A :=
  @castWriterT W A ident Monoid_W Monoid_W'.

Definition evalWriter
  {W A : Type}
  (Monoid_W : Monoid W) :
  writer Monoid_W A -> A :=
  fun c => pfst (@runWriter W A Monoid_W c).

Definition execWriter
  {W A : Type}
  (Monoid_W : Monoid W) :
  writer Monoid_W A -> W :=
  fun c => psnd (@runWriter W A Monoid_W c).


(* Extracted target lemma. *)
Lemma mapWriterT_compose
  {W W' W'' A B C : Type}
  {m n o : Type -> Type}
  (Monoid_W : Monoid W)
  (Monoid_W' : Monoid W')
  (Monoid_W'' : Monoid W'')
  (f : m (pprod A W) -> n (pprod B W'))
  (g : n (pprod B W') -> o (pprod C W''))
  (c : writerT Monoid_W m A) :
  @mapWriterT W' W'' B C n o Monoid_W' Monoid_W'' g
    (@mapWriterT W W' A B m n Monoid_W Monoid_W' f c) =
  @mapWriterT W W'' A C m o Monoid_W Monoid_W'' (fun x => g (f x)) c.
Proof.
  destruct c.
  reflexivity.
Qed.

End CoqLoad_995b8ce57051.
