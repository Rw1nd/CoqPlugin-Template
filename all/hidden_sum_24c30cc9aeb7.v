(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_sum_inl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_24c30cc9aeb7.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_sum_inl :
  forall (P Q : Type), Hidden P -> Hidden (P + Q).
Proof.
  intros P Q h.
  destruct h as [p].
  constructor.
  exact (inl p).
Qed.

End CoqLoad_24c30cc9aeb7.
