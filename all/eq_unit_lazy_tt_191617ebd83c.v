(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_74_theories_Data_Lazy.v
   Target lemma: lazy_eq_by_tt
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_191617ebd83c.
Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Structures.Functor.

Require Import Coq.Logic.FunctionalExtensionality.

Definition Lazy (t : Type) : Type := unit -> t.

Definition _lazy {T : Type} (l : T) : Lazy T := fun _ => l.

Definition force {T : Type} (l : Lazy T) : T := l tt.

Lemma unit_fun_pointwise_from_tt :
  forall (T : Type) (f g : unit -> T),
    f tt = g tt ->
    forall u : unit, f u = g u.
Proof.
  intros T f g H [].
  exact H.
Qed.

Lemma unit_fun_eq_from_tt :
  forall (T : Type) (f g : unit -> T),
    f tt = g tt ->
    f = g.
Proof.
  intros T f g H.
  apply functional_extensionality.
  intro u.
  apply unit_fun_pointwise_from_tt.
  exact H.
Qed.


(* Extracted target lemma. *)
Lemma lazy_eq_by_tt :
  forall (T : Type) (l1 l2 : Lazy T),
    l1 tt = l2 tt ->
    l1 = l2.
Proof.
  intros T l1 l2 H.
  apply unit_fun_eq_from_tt.
  exact H.
Qed.

End CoqLoad_191617ebd83c.
