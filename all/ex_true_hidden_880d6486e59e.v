(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: exists_true_to_Hidden
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_880d6486e59e.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma exists_true_to_Hidden :
  forall (P : Type), (exists p : P, True) -> Hidden P.
Proof.
  intros P h.
  destruct h as [p _].
  constructor.
  exact p.
Qed.

End CoqLoad_880d6486e59e.
