(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_pc_incr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a0fbf44201e6.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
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

End CoqLoad_a0fbf44201e6.
