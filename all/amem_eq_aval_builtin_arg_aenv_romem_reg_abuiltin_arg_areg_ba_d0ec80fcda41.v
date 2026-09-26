(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_abuiltin_arg_reg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d0ec80fcda41.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_abuiltin_arg_reg :
  forall ae am rm r,
    abuiltin_arg ae am rm (BA r) = areg ae r.
Proof.
  reflexivity.
Qed.

End CoqLoad_d0ec80fcda41.
