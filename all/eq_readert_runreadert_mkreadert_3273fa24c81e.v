(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_51_theories_Data_Monads_ReaderMonad.v
   Target lemma: runReaderT_mkReaderT
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3273fa24c81e.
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


(* Extracted target lemma. *)
Lemma runReaderT_mkReaderT :
    forall t (f : S -> m t),
      runReaderT (mkReaderT f) = f.
  Proof.
    intros t f.
    reflexivity.
  Qed.

End ReaderTDef.
End CoqLoad_3273fa24c81e.
