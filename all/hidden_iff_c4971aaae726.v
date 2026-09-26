(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_Prop_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c4971aaae726.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Theorem Hidden_Prop_iff :
  forall (P : Prop), Hidden P <-> P.
Proof.
  intros P.
  split.
  - intros h.
    destruct h as [p].
    exact p.
  - intros p.
    constructor.
    exact p.
Qed.

End CoqLoad_c4971aaae726.
