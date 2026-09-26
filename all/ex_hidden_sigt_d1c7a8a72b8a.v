(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_exists_hidden_to_sigT
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d1c7a8a72b8a.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_exists_hidden_to_sigT :
  forall (A : Type) (B : A -> Type),
    (exists x : A, Hidden (B x)) -> Hidden { x : A & B x }.
Proof.
  intros A B h.
  destruct h as [x hy].
  destruct hy as [y].
  constructor.
  exact (@existT A B x y).
Qed.

End CoqLoad_d1c7a8a72b8a.
