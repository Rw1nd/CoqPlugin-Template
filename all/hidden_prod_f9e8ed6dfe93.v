(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_prod_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f9e8ed6dfe93.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_prod_intro :
  forall (P Q : Type), Hidden P -> Hidden Q -> Hidden (P * Q).
Proof.
  intros P Q hp hq.
  destruct hp as [p].
  destruct hq as [q].
  constructor.
  exact (p, q).
Qed.

End CoqLoad_f9e8ed6dfe93.
