(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_max_outgoing_2_ge
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1e888a827517.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.

Lemma user_max_outgoing_1_ge :
  forall accu l, accu <= max_outgoing_1 accu l.
Proof.
  intros accu l.
  destruct l as [r | sl ofs ty]; simpl.
  - apply Z.le_refl.
  - destruct sl; simpl; try apply Z.le_refl; apply Z.le_max_l.
Qed.


(* Extracted target lemma. *)
Lemma user_max_outgoing_2_ge :
  forall accu rl, accu <= max_outgoing_2 accu rl.
Proof.
  intros accu rl.
  destruct rl as [l | l1 l2]; simpl.
  - apply user_max_outgoing_1_ge.
  - eapply Z.le_trans.
    + apply user_max_outgoing_1_ge.
    + apply user_max_outgoing_1_ge.
Qed.

End CoqLoad_1e888a827517.
