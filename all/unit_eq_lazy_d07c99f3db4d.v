(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: lazy_eq_by_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d07c99f3db4d.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.


(* Extracted target lemma. *)
Lemma lazy_eq_by_pointwise :
  forall (T : Type) (l1 l2 : Lazy T),
    (forall u : unit, l1 u = l2 u) ->
    l1 = l2.
Proof.
  intros T l1 l2 H.
  apply functional_extensionality.
  intro u.
  apply H.
Qed.

End CoqLoad_d07c99f3db4d.
