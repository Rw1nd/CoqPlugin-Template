(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_prog_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c4fa2787d6a6.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_prog_elim:
  forall prog tprog,
    match_prog prog tprog ->
    match_program (fun cu f tf =>
                      tf = Constprop.transf_fundef (ValueAnalysis.romem_for cu) f)
                   eq prog tprog.
Proof.
  intros; exact H.
Qed.

End CoqLoad_c4fa2787d6a6.
