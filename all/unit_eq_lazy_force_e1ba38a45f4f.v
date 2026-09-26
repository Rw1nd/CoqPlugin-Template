(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: lazy_apply_force
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e1ba38a45f4f.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.

Lemma lazy_apply_tt :
  forall (T : Type) (l : Lazy T) (u : unit), l u = l tt.
Proof.
  intros T l [].
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma lazy_apply_force :
  forall (T : Type) (l : Lazy T) (u : unit), l u = force l.
Proof.
  intros T l u.
  unfold force.
  apply lazy_apply_tt.
Qed.

End CoqLoad_e1ba38a45f4f.
