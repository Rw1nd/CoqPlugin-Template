(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_aregs_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_281898ae0221.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_aregs_nil :
  forall ae,
    aregs ae nil = nil.
Proof.
  reflexivity.
Qed.

End CoqLoad_281898ae0221.
