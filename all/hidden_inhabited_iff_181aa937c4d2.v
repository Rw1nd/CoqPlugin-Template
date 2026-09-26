(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_iff_inhabited
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_181aa937c4d2.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.

Lemma Hidden_implies_inhabited :
  forall (P : Type), Hidden P -> inhabited P.
Proof.
  intros P h.
  destruct h as [p].
  constructor.
  exact p.
Qed.

Lemma inhabited_implies_Hidden :
  forall (P : Type), inhabited P -> Hidden P.
Proof.
  intros P h.
  destruct h as [p].
  constructor.
  exact p.
Qed.


(* Extracted target lemma. *)
Theorem Hidden_iff_inhabited :
  forall (P : Type), Hidden P <-> inhabited P.
Proof.
  intros P.
  split.
  - apply Hidden_implies_inhabited.
  - apply inhabited_implies_Hidden.
Qed.

End CoqLoad_181aa937c4d2.
