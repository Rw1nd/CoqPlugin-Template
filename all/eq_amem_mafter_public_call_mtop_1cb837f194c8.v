(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_mafter_public_call_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1cb837f194c8.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_mafter_public_call_eq :
  mafter_public_call = mtop.
Proof.
  reflexivity.
Qed.

End CoqLoad_1cb837f194c8.
