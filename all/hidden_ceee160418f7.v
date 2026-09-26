(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_elim_Prop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ceee160418f7.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_elim_Prop :
  forall (P : Type) (R : Prop), (P -> R) -> Hidden P -> R.
Proof.
  intros P R HP h.
  destruct h as [p].
  apply HP.
  exact p.
Qed.

End CoqLoad_ceee160418f7.
