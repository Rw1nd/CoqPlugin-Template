(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_bind
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c4f6c3f2a6c0.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_bind :
  forall (P Q : Type), (P -> Hidden Q) -> Hidden P -> Hidden Q.
Proof.
  intros P Q f h.
  destruct h as [p].
  exact (f p).
Qed.

End CoqLoad_c4f6c3f2a6c0.
