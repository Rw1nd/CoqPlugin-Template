(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_contra_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_189fcee67138.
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


(* Extracted target lemma. *)
Lemma Hidden_contra_empty :
  forall (P : Type), (P -> False) -> Hidden P -> False.
Proof.
  intros P np h.
  exact (Hidden_not_empty P h np).
Qed.

End CoqLoad_189fcee67138.
