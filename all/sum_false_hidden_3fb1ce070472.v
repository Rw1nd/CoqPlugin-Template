(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_decidable_recover
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3fb1ce070472.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.

Lemma Hidden_not_empty :
  forall (P : Type), Hidden P -> (P -> False) -> False.
Proof.
  intros P h np.
  destruct h as [p].
  apply np.
  exact p.
Qed.

Lemma Hidden_contra_empty :
  forall (P : Type), (P -> False) -> Hidden P -> False.
Proof.
  intros P np h.
  exact (Hidden_not_empty P h np).
Qed.


(* Extracted target lemma. *)
Theorem Hidden_decidable_recover :
  forall (P : Type), P + (P -> False) -> Hidden P -> P.
Proof.
  intros P d h.
  destruct d as [p | np].
  - exact p.
  - destruct (Hidden_contra_empty P np h).
Qed.

End CoqLoad_3fb1ce070472.
