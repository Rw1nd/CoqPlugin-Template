(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: lazy_force_eta
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3e71fa7c6cf3.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.

Lemma lazy_force_pointwise :
  forall (T : Type) (l : Lazy T) (u : unit), _lazy (force l) u = l u.
Proof.
  intros T l [].
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma lazy_force_eta :
  forall (T : Type) (l : Lazy T), _lazy (force l) = l.
Proof.
  intros T l.
  apply functional_extensionality.
  intro u.
  apply lazy_force_pointwise.
Qed.

End CoqLoad_3e71fa7c6cf3.
