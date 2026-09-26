(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_sigT_to_exists_hidden
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ed0c0c3f8488.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.


(* Extracted target lemma. *)
Lemma Hidden_sigT_to_exists_hidden :
  forall (A : Type) (B : A -> Type),
    Hidden { x : A & B x } -> exists x : A, Hidden (B x).
Proof.
  intros A B h.
  destruct h as [s].
  destruct s as [x y].
  exists x.
  constructor.
  exact y.
Qed.

End CoqLoad_ed0c0c3f8488.
