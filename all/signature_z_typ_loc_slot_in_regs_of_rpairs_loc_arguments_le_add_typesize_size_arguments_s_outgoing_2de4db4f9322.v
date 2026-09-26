(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_size_arguments_outgoing_bound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2de4db4f9322.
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

Lemma user_fold_left_max_outgoing_2_bound :
  forall (l: list (rpair loc)) accu ofs ty,
  ofs + typesize ty <= accu \/
  In (S Outgoing ofs ty) (regs_of_rpairs l) ->
  ofs + typesize ty <= List.fold_left max_outgoing_2 l accu.
Proof.
  induction l as [|rp l IH]; intros accu ofs ty H; simpl in *.
  - destruct H as [H | H].
    + exact H.
    + contradiction.
  - apply IH.
    destruct H as [H | H].
    + left.
      eapply Z.le_trans.
      * exact H.
      * apply user_max_outgoing_2_ge.
    + apply in_app_or in H.
      destruct H as [H | H].
      * left. apply user_max_outgoing_2_bound_rpair. exact H.
      * right. exact H.
Qed.


(* Extracted target lemma. *)
Lemma user_size_arguments_outgoing_bound :
  forall s ofs ty,
  In (S Outgoing ofs ty) (regs_of_rpairs (loc_arguments s)) ->
  ofs + typesize ty <= size_arguments s.
Proof.
  intros s ofs ty H.
  unfold size_arguments.
  eapply user_fold_left_max_outgoing_2_bound.
  right; exact H.
Qed.

End CoqLoad_2de4db4f9322.
