(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_51_theories_Data_Monads_ReaderMonad.v
   Target lemma: readerT_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aefea057021b.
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
Lemma readerT_eq :
    forall t (r1 r2 : readerT t),
      (forall s : S, runReaderT r1 s = runReaderT r2 s) ->
      r1 = r2.
  Proof.
    intros t r1 r2 H.
    destruct r1 as [f].
    destruct r2 as [g].
    simpl in H.
    f_equal.
    apply functional_extensionality.
    intro s.
    apply H.
  Qed.

End ReaderTDef.
End CoqLoad_aefea057021b.
