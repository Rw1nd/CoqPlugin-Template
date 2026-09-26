(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e2697b852104.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_map :
  forall (P Q : Type), (P -> Q) -> Hidden P -> Hidden Q.
Proof.
  intros P Q f h.
  destruct h as [p].
  constructor.
  exact (f p).
Qed.

End CoqLoad_e2697b852104.
