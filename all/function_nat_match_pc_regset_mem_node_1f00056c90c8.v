(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_pc_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1f00056c90c8.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_pc_refl:
  forall f rs m n pc,
    match_pc f rs m n pc pc.
Proof.
  intros; constructor.
Qed.

End CoqLoad_1f00056c90c8.
