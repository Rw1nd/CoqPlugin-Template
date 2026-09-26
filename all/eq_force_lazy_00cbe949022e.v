(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: force_lazy
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_00cbe949022e.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.


(* Extracted target lemma. *)
Lemma force_lazy :
  forall (T : Type) (x : T), force (_lazy x) = x.
Proof.
  intros T x.
  reflexivity.
Qed.

End CoqLoad_00cbe949022e.
