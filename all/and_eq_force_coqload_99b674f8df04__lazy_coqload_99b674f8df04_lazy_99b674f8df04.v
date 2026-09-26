(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: force_lazy_isomorphism
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_99b674f8df04.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.

Lemma force_lazy :
  forall (T : Type) (x : T), force (_lazy x) = x.
Proof.
  intros T x.
  reflexivity.
Qed.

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
Theorem force_lazy_isomorphism :
  forall (T : Type),
    (forall x : T, force (_lazy x) = x) /\
    (forall l : Lazy T, _lazy (force l) = l).
Proof.
  intros T.
  split.
  - apply force_lazy.
  - apply lazy_force_eta.
Qed.

End CoqLoad_99b674f8df04.
