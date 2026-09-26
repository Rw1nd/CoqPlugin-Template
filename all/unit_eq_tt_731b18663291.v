(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: unit_fun_pointwise_from_tt
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_731b18663291.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.


(* Extracted target lemma. *)
Lemma unit_fun_pointwise_from_tt :
  forall (T : Type) (f g : unit -> T),
    f tt = g tt ->
    forall u : unit, f u = g u.
Proof.
  intros T f g H [].
  exact H.
Qed.

End CoqLoad_731b18663291.
