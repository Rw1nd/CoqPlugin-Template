(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_prod_snd
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2a94734cf2e2.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_prod_snd :
  forall (P Q : Type), Hidden (P * Q) -> Hidden Q.
Proof.
  intros P Q h.
  destruct h as [pq].
  destruct pq as [p q].
  constructor.
  exact q.
Qed.

End CoqLoad_2a94734cf2e2.
