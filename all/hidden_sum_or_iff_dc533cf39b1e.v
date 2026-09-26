(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_sum_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dc533cf39b1e.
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

Lemma Hidden_sum_case :
  forall (P Q : Type), Hidden (P + Q) -> Hidden P \/ Hidden Q.
Proof.
  intros P Q h.
  destruct h as [pq].
  destruct pq as [p | q].
  - left.
    constructor.
    exact p.
  - right.
    constructor.
    exact q.
Qed.

Lemma Hidden_sum_from_or :
  forall (P Q : Type), Hidden P \/ Hidden Q -> Hidden (P + Q).
Proof.
  intros P Q h.
  destruct h as [hp | hq].
  - exact (Hidden_sum_inl P Q hp).
  - exact (Hidden_sum_inr P Q hq).
Qed.


(* Extracted target lemma. *)
Theorem Hidden_sum_iff :
  forall (P Q : Type), Hidden (P + Q) <-> Hidden P \/ Hidden Q.
Proof.
  intros P Q.
  split.
  - apply Hidden_sum_case.
  - apply Hidden_sum_from_or.
Qed.

End CoqLoad_dc533cf39b1e.
