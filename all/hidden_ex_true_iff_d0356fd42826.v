(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_iff_exists_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d0356fd42826.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.

Lemma Hidden_to_exists_true :
  forall (P : Type), Hidden P -> exists p : P, True.
Proof.
  intros P h.
  destruct h as [p].
  exists p.
  exact I.
Qed.

Lemma exists_true_to_Hidden :
  forall (P : Type), (exists p : P, True) -> Hidden P.
Proof.
  intros P h.
  destruct h as [p _].
  constructor.
  exact p.
Qed.


(* Extracted target lemma. *)
Theorem Hidden_iff_exists_true :
  forall (P : Type), Hidden P <-> exists p : P, True.
Proof.
  intros P.
  split.
  - apply Hidden_to_exists_true.
  - apply exists_true_to_Hidden.
Qed.

End CoqLoad_d0356fd42826.
