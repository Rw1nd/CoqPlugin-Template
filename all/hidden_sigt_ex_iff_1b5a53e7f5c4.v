(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_sigT_iff_exists_hidden
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1b5a53e7f5c4.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.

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


(* Extracted target lemma. *)
Theorem Hidden_sigT_iff_exists_hidden :
  forall (A : Type) (B : A -> Type),
    Hidden { x : A & B x } <-> exists x : A, Hidden (B x).
Proof.
  intros A B.
  split.
  - apply Hidden_sigT_to_exists_hidden.
  - apply Hidden_exists_hidden_to_sigT.
Qed.

End CoqLoad_1b5a53e7f5c4.
