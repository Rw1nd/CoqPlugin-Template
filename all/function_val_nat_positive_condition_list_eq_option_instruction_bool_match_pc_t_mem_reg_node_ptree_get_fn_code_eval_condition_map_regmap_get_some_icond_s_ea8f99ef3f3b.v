(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_pc_cond_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ea8f99ef3f3b.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_pc_cond_intro:
  forall f rs m n pc cond args s1 s2 pc',
    f.(fn_code) ! pc = Some (Icond cond args s1 s2) ->
    (forall b,
        eval_condition cond (rs ## args) m = Some b ->
        match_pc f rs m n (if b then s1 else s2) pc') ->
    match_pc f rs m (S n) pc pc'.
Proof.
  intros f rs m n pc cond args s1 s2 pc' Hcode Hcond.
  eapply match_pc_cond.
  - exact Hcode.
  - intros b Hb.
    apply Hcond.
    exact Hb.
Qed.

End CoqLoad_ea8f99ef3f3b.
