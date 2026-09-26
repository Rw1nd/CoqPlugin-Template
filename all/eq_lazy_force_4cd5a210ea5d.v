(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: force_injective
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4cd5a210ea5d.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.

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

Lemma force_eq_lazy_eq :
  forall (T : Type) (l1 l2 : Lazy T),
    force l1 = force l2 ->
    l1 = l2.
Proof.
  intros T l1 l2 H.
  apply functional_extensionality.
  intro u.
  apply force_eq_pointwise.
  exact H.
Qed.


(* Extracted target lemma. *)
Lemma force_injective :
  forall (T : Type) (l1 l2 : Lazy T),
    force l1 = force l2 ->
    l1 = l2.
Proof.
  intros T l1 l2 H.
  apply force_eq_lazy_eq.
  exact H.
Qed.

End CoqLoad_4cd5a210ea5d.
