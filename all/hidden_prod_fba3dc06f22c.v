(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_prod_fst
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fba3dc06f22c.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_prod_fst :
  forall (P Q : Type), Hidden (P * Q) -> Hidden P.
Proof.
  intros P Q h.
  destruct h as [pq].
  destruct pq as [p q].
  constructor.
  exact p.
Qed.

End CoqLoad_fba3dc06f22c.
