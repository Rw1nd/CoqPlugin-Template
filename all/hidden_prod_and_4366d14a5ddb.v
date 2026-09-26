(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_prod_to_conj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4366d14a5ddb.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.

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


(* Extracted target lemma. *)
Lemma Hidden_prod_to_conj :
  forall (P Q : Type), Hidden (P * Q) -> Hidden P /\ Hidden Q.
Proof.
  intros P Q h.
  split.
  - exact (Hidden_prod_fst P Q h).
  - exact (Hidden_prod_snd P Q h).
Qed.

End CoqLoad_4366d14a5ddb.
