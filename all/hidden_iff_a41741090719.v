(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_iff_morphism
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a41741090719.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.

Lemma Hidden_map :
  forall (P Q : Type), (P -> Q) -> Hidden P -> Hidden Q.
Proof.
  intros P Q f h.
  destruct h as [p].
  constructor.
  exact (f p).
Qed.


(* Extracted target lemma. *)
Theorem Hidden_iff_morphism :
  forall (P Q : Type), (P -> Q) -> (Q -> P) -> Hidden P <-> Hidden Q.
Proof.
  intros P Q f g.
  split.
  - intro h.
    exact (Hidden_map P Q f h).
  - intro h.
    exact (Hidden_map Q P g h).
Qed.

End CoqLoad_a41741090719.
