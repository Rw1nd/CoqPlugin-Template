(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_sig_to_exists
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a4dbeb7ae824.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_sig_to_exists :
  forall (A : Type) (R : A -> Prop),
    Hidden { x : A | R x } -> exists x : A, R x.
Proof.
  intros A R h.
  destruct h as [s].
  destruct s as [x rx].
  exists x.
  exact rx.
Qed.

End CoqLoad_a4dbeb7ae824.
