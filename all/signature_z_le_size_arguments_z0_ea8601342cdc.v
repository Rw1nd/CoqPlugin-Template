(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_size_arguments_nonneg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ea8601342cdc.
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

Lemma user_fold_left_max_outgoing_2_ge :
  forall (l: list (rpair loc)) accu,
  accu <= List.fold_left max_outgoing_2 l accu.
Proof.
  induction l as [|rp l IH]; intros accu; simpl.
  - apply Z.le_refl.
  - eapply Z.le_trans.
    + apply user_max_outgoing_2_ge.
    + apply IH.
Qed.


(* Extracted target lemma. *)
Lemma user_size_arguments_nonneg :
  forall s, 0 <= size_arguments s.
Proof.
  intro s.
  unfold size_arguments.
  apply user_fold_left_max_outgoing_2_ge.
Qed.

End CoqLoad_ea8601342cdc.
