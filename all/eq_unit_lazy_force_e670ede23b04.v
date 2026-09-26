(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: force_eq_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e670ede23b04.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.


(* Extracted target lemma. *)
Lemma force_eq_pointwise :
  forall (T : Type) (l1 l2 : Lazy T),
    force l1 = force l2 ->
    forall u : unit, l1 u = l2 u.
Proof.
  intros T l1 l2 H u.
  unfold force in H.
  destruct u.
  exact H.
Qed.

End CoqLoad_e670ede23b04.
