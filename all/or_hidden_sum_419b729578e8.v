(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_sum_from_or
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_419b729578e8.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.

Lemma Hidden_sum_inl :
  forall (P Q : Type), Hidden P -> Hidden (P + Q).
Proof.
  intros P Q h.
  destruct h as [p].
  constructor.
  exact (inl p).
Qed.

Lemma Hidden_sum_inr :
  forall (P Q : Type), Hidden Q -> Hidden (P + Q).
Proof.
  intros P Q h.
  destruct h as [q].
  constructor.
  exact (inr q).
Qed.


(* Extracted target lemma. *)
Lemma Hidden_sum_from_or :
  forall (P Q : Type), Hidden P \/ Hidden Q -> Hidden (P + Q).
Proof.
  intros P Q h.
  destruct h as [hp | hq].
  - exact (Hidden_sum_inl P Q hp).
  - exact (Hidden_sum_inr P Q hq).
Qed.

End CoqLoad_419b729578e8.
