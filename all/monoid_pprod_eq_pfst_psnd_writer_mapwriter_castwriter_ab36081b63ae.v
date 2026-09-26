(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_61_theories_Data_Monads_WriterMonad.v
   Target lemma: mapWriter_eq_castWriter
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ab36081b63ae.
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

Lemma mkIdent_unIdent
  {A : Type}
  (x : ident A) :
  mkIdent (unIdent x) = x.
Proof.
  destruct x.
  reflexivity.
Qed.

Lemma pprod_eq
  {A B : Type}
  (x y : pprod A B) :
  pfst x = pfst y ->
  psnd x = psnd y ->
  x = y.
Proof.
  destruct x, y.
  simpl.
  intros.
  subst.
  reflexivity.
Qed.

Lemma writerT_eq
  {S : Type}
  (Monoid_S : Monoid S)
  {m : Type -> Type}
  {t : Type}
  (x y : writerT Monoid_S m t) :
  runWriterT x = runWriterT y ->
  x = y.
Proof.
  destruct x, y.
  simpl.
  intro H.
  subst.
  reflexivity.
Qed.

Lemma runWriter_unfold
  {W A : Type}
  (Monoid_W : Monoid W)
  (c : writer Monoid_W A) :
  @runWriter W A Monoid_W c = unIdent (runWriterT c).
Proof.
  reflexivity.
Qed.

Lemma writer_eq
  {W A : Type}
  (Monoid_W : Monoid W)
  (x y : writer Monoid_W A) :
  @runWriter W A Monoid_W x = @runWriter W A Monoid_W y ->
  x = y.
Proof.
  intro Hrun.
  (* Lift equality of `runWriter` to equality of the underlying `runWriterT`. *)
  rewrite (@runWriter_unfold W A Monoid_W x) in Hrun.
  rewrite (@runWriter_unfold W A Monoid_W y) in Hrun.
  apply f_equal with (f := mkIdent) in Hrun.
  rewrite (mkIdent_unIdent (runWriterT x)) in Hrun.
  rewrite (mkIdent_unIdent (runWriterT y)) in Hrun.
  (* Now `writerT_eq` finishes. *)
  apply writerT_eq.
  exact Hrun.
Qed.

Lemma runWriter_mapWriter
  {W W' A B : Type}
  (Monoid_W : Monoid W)
  (Monoid_W' : Monoid W')
  (f : pprod A W -> pprod B W')
  (c : writer Monoid_W A) :
  @runWriter W' B Monoid_W' (@mapWriter W W' A B Monoid_W Monoid_W' f c) =
  f (@runWriter W A Monoid_W c).
Proof.
  destruct c as [x].
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma mapWriter_eq_castWriter
  {W A : Type}
  (Monoid_W : Monoid W)
  (Monoid_W' : Monoid W)
  (f : pprod A W -> pprod A W)
  (Hfst : forall x, pfst (f x) = pfst x)
  (Hsnd : forall x, psnd (f x) = psnd x) :
  forall c,
    @mapWriter W W A A Monoid_W Monoid_W' f c =
    @castWriter W A Monoid_W Monoid_W' c.
Proof.
  intro c.
  apply writer_eq.
  rewrite (@runWriter_mapWriter W W A A Monoid_W Monoid_W' f c).
  unfold castWriter.
  simpl.
  apply pprod_eq.
  - apply Hfst.
  - apply Hsnd.
Qed.

End CoqLoad_ab36081b63ae.
