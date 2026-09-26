(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_51_theories_Data_Monads_ReaderMonad.v
   Target lemma: runReader_mkReader
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8835e2ab167d.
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


(* Extracted target lemma. *)
Lemma runReader_mkReader :
    forall t (f : S -> t),
      runReader (mkReader f) = f.
  Proof.
    intros t f.
    reflexivity.
  Qed.

End ReaderDef.
End CoqLoad_8835e2ab167d.
