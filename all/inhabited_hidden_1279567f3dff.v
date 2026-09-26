(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: inhabited_implies_Hidden
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1279567f3dff.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma inhabited_implies_Hidden :
  forall (P : Type), inhabited P -> Hidden P.
Proof.
  intros P h.
  destruct h as [p].
  constructor.
  exact p.
Qed.

End CoqLoad_1279567f3dff.
