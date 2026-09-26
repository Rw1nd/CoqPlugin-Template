(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: force_lazy_force
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_520db73db322.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.


(* Extracted target lemma. *)
Lemma force_lazy_force :
  forall (T : Type) (l : Lazy T), force (_lazy (force l)) = force l.
Proof.
  intros T l.
  reflexivity.
Qed.

End CoqLoad_520db73db322.
