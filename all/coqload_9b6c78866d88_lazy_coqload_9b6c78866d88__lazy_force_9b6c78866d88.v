(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: lazy_rect_by_force
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9b6c78866d88.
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

Lemma lazy_force_eta :
  forall (T : Type) (l : Lazy T), _lazy (force l) = l.
Proof.
  intros T l.
  apply functional_extensionality.
  intro u.
  apply lazy_force_pointwise.
Qed.


(* Extracted target lemma. *)
Lemma lazy_rect_by_force :
  forall (T : Type) (P : Lazy T -> Prop),
    (forall l : Lazy T, P (_lazy (force l))) ->
    forall l : Lazy T, P l.
Proof.
  intros T P H l.
  rewrite <- (lazy_force_eta T l).
  apply H.
Qed.

End CoqLoad_9b6c78866d88.
