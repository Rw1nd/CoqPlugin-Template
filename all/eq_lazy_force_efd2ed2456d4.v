(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: force_respects_equality
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_efd2ed2456d4.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.


(* Extracted target lemma. *)
Lemma force_respects_equality :
  forall (T : Type) (l1 l2 : Lazy T), l1 = l2 -> force l1 = force l2.
Proof.
  intros T l1 l2 H.
  subst.
  reflexivity.
Qed.

End CoqLoad_efd2ed2456d4.
