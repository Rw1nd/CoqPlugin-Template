(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: unit_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6293c6e61f25.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.


(* Extracted target lemma. *)
Lemma unit_singleton :
  forall u : unit, u = tt.
Proof.
  intros [].
  reflexivity.
Qed.

End CoqLoad_6293c6e61f25.
