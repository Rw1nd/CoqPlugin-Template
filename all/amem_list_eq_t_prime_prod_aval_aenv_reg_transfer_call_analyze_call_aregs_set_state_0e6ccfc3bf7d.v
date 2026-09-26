(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_call_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0e6ccfc3bf7d.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_call_eq :
  forall ae am args res,
    transfer_call ae am args res =
    let (av, am') := analyze_call am (aregs ae args) in
    VA.State (AE.set res av ae) am'.
Proof.
  reflexivity.
Qed.

End CoqLoad_0e6ccfc3bf7d.
