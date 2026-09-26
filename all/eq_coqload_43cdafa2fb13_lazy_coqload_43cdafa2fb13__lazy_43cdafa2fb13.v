(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: lazy_injective
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_43cdafa2fb13.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.


(* Extracted target lemma. *)
Lemma lazy_injective :
  forall (T : Type) (x y : T),
    _lazy x = _lazy y ->
    x = y.
Proof.
  intros T x y H.
  apply (f_equal (@force T)) in H.
  exact H.
Qed.

End CoqLoad_43cdafa2fb13.
