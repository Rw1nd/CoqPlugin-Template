(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_54_theories_Tactics_Hide.v
   Target lemma: Hidden_sig_iff_exists
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d150c9b2672f.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Datatypes.

Require Import Coq.Init.Specif.

Inductive Hidden (P : Type) : Prop :=
| hidden : forall p : P, Hidden P.

Lemma Hidden_sig_to_exists :
  forall (A : Type) (R : A -> Prop),
    Hidden { x : A | R x } -> exists x : A, R x.
Proof.
  intros A R h.
  destruct h as [s].
  destruct s as [x rx].
  exists x.
  exact rx.
Qed.

Lemma exists_to_Hidden_sig :
  forall (A : Type) (R : A -> Prop),
    (exists x : A, R x) -> Hidden { x : A | R x }.
Proof.
  intros A R h.
  destruct h as [x rx].
  constructor.
  exact (@exist A R x rx).
Qed.


(* Extracted target lemma. *)
Theorem Hidden_sig_iff_exists :
  forall (A : Type) (R : A -> Prop),
    Hidden { x : A | R x } <-> exists x : A, R x.
Proof.
  intros A R.
  split.
  - apply Hidden_sig_to_exists.
  - apply exists_to_Hidden_sig.
Qed.

End CoqLoad_d150c9b2672f.
