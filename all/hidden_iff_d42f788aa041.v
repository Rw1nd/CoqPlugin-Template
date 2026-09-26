(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_idempotent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d42f788aa041.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Theorem Hidden_idempotent :
  forall (P : Type), Hidden (Hidden P) <-> Hidden P.
Proof.
  intros P.
  split.
  - intros h.
    destruct h as [hp].
    exact hp.
  - intros h.
    constructor.
    exact h.
Qed.

End CoqLoad_d42f788aa041.
