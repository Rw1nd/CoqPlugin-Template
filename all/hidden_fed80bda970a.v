(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fed80bda970a.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_intro : forall (P : Type), P -> Hidden P.
Proof.
  intros P p.
  constructor.
  exact p.
Qed.

End CoqLoad_fed80bda970a.
