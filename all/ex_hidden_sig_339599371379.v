(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: exists_to_Hidden_sig
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_339599371379.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma exists_to_Hidden_sig :
  forall (A : Type) (R : A -> Prop),
    (exists x : A, R x) -> Hidden { x : A | R x }.
Proof.
  intros A R h.
  destruct h as [x rx].
  constructor.
  exact (@exist A R x rx).
Qed.

End CoqLoad_339599371379.
