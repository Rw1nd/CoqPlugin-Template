(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_pc_monotone
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fd26a6452ecd.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.

Lemma user_match_pc_incr:
  forall f rs m n pc pc',
    match_pc f rs m n pc pc' ->
    match_pc f rs m (S n) pc pc'.
Proof.
  intros f rs m n pc pc' H.
  induction H.
  - constructor.
  - eapply match_pc_nop; eauto.
  - eapply match_pc_cond; eauto.
Qed.


(* Extracted target lemma. *)
Lemma user_match_pc_monotone:
  forall f rs m n pc pc' k,
    match_pc f rs m n pc pc' ->
    match_pc f rs m (k + n) pc pc'.
Proof.
  intros f rs m n pc pc' k H.
  induction k; simpl.
  - exact H.
  - apply user_match_pc_incr. exact IHk.
Qed.

End CoqLoad_fd26a6452ecd.
