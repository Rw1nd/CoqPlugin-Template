(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_pc_zero_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_82880a80238b.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_pc_zero_eq:
  forall f rs m pc pc',
    match_pc f rs m O pc pc' ->
    pc = pc'.
Proof.
  intros f rs m pc pc' H.
  inversion H; reflexivity.
Qed.

End CoqLoad_82880a80238b.
