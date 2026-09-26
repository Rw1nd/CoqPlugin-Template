(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_mafter_private_call_top
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6c5d413b4792.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_mafter_private_call_top :
  forall am,
    am_top (mafter_private_call am) = plub (ab_summary (am_stack am)) Nonstack.
Proof.
  reflexivity.
Qed.

End CoqLoad_6c5d413b4792.
