(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_51_theories_Data_Monads_ReaderMonad.v
   Target lemma: runReaderT_readerT_ap
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_83e0ab31e846.
Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Structures.Monoid.

Require Import Coq.Logic.FunctionalExtensionality.

Set Implicit Arguments.

Definition ap_compose {A B C : Type} (f : B -> C) (g : A -> B) (x : A) : C :=
  f (g x).

Section ReaderTDef.

Context {S : Type}.

Context {m : Type -> Type}.

Record readerT (t : Type) : Type := mkReaderT { runReaderT : S -> m t }.

End ReaderTDef.

Arguments mkReaderT {S m t} _.

Arguments runReaderT {S m t} _ _.

Section ReaderDef.

Context {S : Type}.

Record reader (t : Type) : Type := mkReader { runReader : S -> t }.

End ReaderDef.

Arguments mkReader {S t} _.

Arguments runReader {S t} _ _.

Section ReaderOps.

Context {S : Type}.

Definition reader_ret {A : Type} (a : A) : reader A :=
    mkReader (fun (_ : S) => a).

Definition reader_bind {A B : Type} (r : reader A) (k : A -> reader B) : reader B :=
    mkReader (fun (s : S) => runReader (k (runReader r s)) s).

Definition reader_map {A B : Type} (f : A -> B) (r : reader A) : reader B :=
    mkReader (fun (s : S) => f (runReader r s)).

Definition reader_ap {A B : Type} (rf : reader (A -> B)) (ra : reader A) : reader B :=
    mkReader (fun (s : S) => runReader rf s (runReader ra s)).

Definition reader_ask : reader S :=
    mkReader (fun (s : S) => s).

Definition reader_asks {A : Type} (f : S -> A) : reader A :=
    mkReader f.

Definition reader_local {A : Type} (f : S -> S) (r : reader A) : reader A :=
    mkReader (fun (s : S) => runReader r (f s)).

End ReaderOps.

Section ReaderTOps.

Context {S : Type}.

Context {m : Type -> Type}.

Context `{Monad m}.

Definition readerT_ret {A : Type} (a : A) : @readerT S m A :=
    mkReaderT (fun (_ : S) => ret a).

Definition readerT_bind {A B : Type} (r : @readerT S m A) (k : A -> @readerT S m B) :
    @readerT S m B :=
    mkReaderT (fun (s : S) => bind (runReaderT r s) (fun a => runReaderT (k a) s)).

Definition readerT_map {A B : Type} (f : A -> B) (r : @readerT S m A) : @readerT S m B :=
    readerT_bind r (fun a => readerT_ret (f a)).

Definition readerT_ap {A B : Type} (rf : @readerT S m (A -> B)) (ra : @readerT S m A) :
    @readerT S m B :=
    mkReaderT
      (fun (s : S) =>
         bind (runReaderT rf s)
              (fun f =>
                 bind (runReaderT ra s)
                      (fun a => ret (f a)))).

Definition readerT_ask : @readerT S m S :=
    mkReaderT (fun (s : S) => ret s).

Definition readerT_asks {A : Type} (f : S -> A) : @readerT S m A :=
    mkReaderT (fun (s : S) => ret (f s)).

Definition readerT_local {A : Type} (f : S -> S) (r : @readerT S m A) : @readerT S m A :=
    mkReaderT (fun (s : S) => runReaderT r (f s)).

Definition readerT_lift {A : Type} (x : m A) : @readerT S m A :=
    mkReaderT (fun (_ : S) => x).


(* Extracted target lemma. *)
Lemma runReaderT_readerT_ap :
    forall A B (rf : readerT (A -> B)) (ra : readerT A) (s : S),
      runReaderT (readerT_ap rf ra) s =
      bind (runReaderT rf s)
           (fun f => bind (runReaderT ra s) (fun a => ret (f a))).
  Proof.
    intros A B rf ra s.
    reflexivity.
  Qed.

End ReaderTOps.
End CoqLoad_83e0ab31e846.
