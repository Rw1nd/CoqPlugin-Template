(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_sum_case
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eb59adf6e96b.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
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

End CoqLoad_eb59adf6e96b.
