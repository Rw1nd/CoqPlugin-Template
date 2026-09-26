(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_max_outgoing_2_bound_rpair
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eb5b8306aaf0.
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

Lemma user_max_outgoing_1_outgoing_bound :
  forall accu ofs ty,
  ofs + typesize ty <= max_outgoing_1 accu (S Outgoing ofs ty).
Proof.
  intros accu ofs ty; simpl.
  apply Z.le_max_r.
Qed.


(* Extracted target lemma. *)
Lemma user_max_outgoing_2_bound_rpair :
  forall accu ofs ty rp,
  In (S Outgoing ofs ty) (regs_of_rpair rp) ->
  ofs + typesize ty <= max_outgoing_2 accu rp.
Proof.
  intros accu ofs ty rp H.
  destruct rp as [l | l1 l2]; simpl in *.
  - destruct H as [H | H].
    + inversion H; subst. apply user_max_outgoing_1_outgoing_bound.
    + contradiction.
  - destruct H as [H | [H | H]].
    + inversion H; subst. simpl.
      eapply Z.le_trans.
      * apply user_max_outgoing_1_outgoing_bound.
      * apply user_max_outgoing_1_ge.
    + inversion H; subst. simpl.
      apply user_max_outgoing_1_outgoing_bound.
    + contradiction.
Qed.

End CoqLoad_eb5b8306aaf0.
