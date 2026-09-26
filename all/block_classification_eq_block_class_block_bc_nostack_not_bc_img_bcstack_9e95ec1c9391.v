(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_bc_nostack_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9e95ec1c9391.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_bc_nostack_inv :
  forall bc b,
    bc_nostack bc ->
    bc b <> BCstack.
Proof.
  intros. unfold bc_nostack in H. auto.
Qed.

End CoqLoad_9e95ec1c9391.
