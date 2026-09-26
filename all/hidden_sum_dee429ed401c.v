(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_sum_inr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dee429ed401c.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_sum_inr :
  forall (P Q : Type), Hidden Q -> Hidden (P + Q).
Proof.
  intros P Q h.
  destruct h as [q].
  constructor.
  exact (inr q).
Qed.

End CoqLoad_dee429ed401c.
