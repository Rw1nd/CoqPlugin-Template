(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_implies_inhabited
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_606bf8e35b5b.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_implies_inhabited :
  forall (P : Type), Hidden P -> inhabited P.
Proof.
  intros P h.
  destruct h as [p].
  constructor.
  exact p.
Qed.

End CoqLoad_606bf8e35b5b.
