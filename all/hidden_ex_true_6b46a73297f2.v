(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_to_exists_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6b46a73297f2.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_to_exists_true :
  forall (P : Type), Hidden P -> exists p : P, True.
Proof.
  intros P h.
  destruct h as [p].
  exists p.
  exact I.
Qed.

End CoqLoad_6b46a73297f2.
