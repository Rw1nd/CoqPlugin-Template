(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: force_observational_equivalence
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_13a6ab37fcd4.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.


(* Extracted target lemma. *)
Lemma force_observational_equivalence :
  forall (T X : Type) (obs : T -> X) (l1 l2 : Lazy T),
    force l1 = force l2 ->
    obs (force l1) = obs (force l2).
Proof.
  intros T X obs l1 l2 H.
  now rewrite H.
Qed.

End CoqLoad_13a6ab37fcd4.
