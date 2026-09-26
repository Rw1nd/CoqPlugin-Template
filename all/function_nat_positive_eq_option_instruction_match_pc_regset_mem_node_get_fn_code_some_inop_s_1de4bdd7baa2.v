(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_pc_nop_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1de4bdd7baa2.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_pc_nop_intro:
  forall f rs m n pc s pc',
    f.(fn_code) ! pc = Some (Inop s) ->
    match_pc f rs m n s pc' ->
    match_pc f rs m (S n) pc pc'.
Proof.
  intros; econstructor; eauto.
Qed.

End CoqLoad_1de4bdd7baa2.
