(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: lazy_eta_expansion
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_41b481628bc9.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.


(* Extracted target lemma. *)
Lemma lazy_eta_expansion :
  forall (T : Type) (l : Lazy T), l = (fun _ => force l).
Proof.
  intros T l.
  apply functional_extensionality.
  intro u.
  unfold force.
  destruct u.
  reflexivity.
Qed.

End CoqLoad_41b481628bc9.
