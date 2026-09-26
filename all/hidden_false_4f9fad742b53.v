(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_not_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4f9fad742b53.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_not_empty :
  forall (P : Type), Hidden P -> (P -> False) -> False.
Proof.
  intros P h np.
  destruct h as [p].
  apply np.
  exact p.
Qed.

End CoqLoad_4f9fad742b53.
