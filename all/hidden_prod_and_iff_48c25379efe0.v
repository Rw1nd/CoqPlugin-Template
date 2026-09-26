(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_prod_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_48c25379efe0.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.

Lemma Hidden_prod_intro :
  forall (P Q : Type), Hidden P -> Hidden Q -> Hidden (P * Q).
Proof.
  intros P Q hp hq.
  destruct hp as [p].
  destruct hq as [q].
  constructor.
  exact (p, q).
Qed.

Lemma Hidden_prod_fst :
  forall (P Q : Type), Hidden (P * Q) -> Hidden P.
Proof.
  intros P Q h.
  destruct h as [pq].
  destruct pq as [p q].
  constructor.
  exact p.
Qed.

Lemma Hidden_prod_snd :
  forall (P Q : Type), Hidden (P * Q) -> Hidden Q.
Proof.
  intros P Q h.
  destruct h as [pq].
  destruct pq as [p q].
  constructor.
  exact q.
Qed.

Lemma Hidden_prod_to_conj :
  forall (P Q : Type), Hidden (P * Q) -> Hidden P /\ Hidden Q.
Proof.
  intros P Q h.
  split.
  - exact (Hidden_prod_fst P Q h).
  - exact (Hidden_prod_snd P Q h).
Qed.

Lemma Hidden_prod_from_conj :
  forall (P Q : Type), Hidden P /\ Hidden Q -> Hidden (P * Q).
Proof.
  intros P Q h.
  destruct h as [hp hq].
  exact (Hidden_prod_intro P Q hp hq).
Qed.


(* Extracted target lemma. *)
Theorem Hidden_prod_iff :
  forall (P Q : Type), Hidden (P * Q) <-> Hidden P /\ Hidden Q.
Proof.
  intros P Q.
  split.
  - apply Hidden_prod_to_conj.
  - apply Hidden_prod_from_conj.
Qed.

End CoqLoad_48c25379efe0.
