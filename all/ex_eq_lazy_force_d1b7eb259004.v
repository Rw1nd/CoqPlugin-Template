(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: force_surjective
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d1b7eb259004.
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


(* Extracted target lemma. *)
Lemma force_surjective :
  forall (T : Type) (x : T), exists l : Lazy T, force l = x.
Proof.
  intros T x.
  exists (_lazy x).
  apply force_lazy.
Qed.

End CoqLoad_d1b7eb259004.
