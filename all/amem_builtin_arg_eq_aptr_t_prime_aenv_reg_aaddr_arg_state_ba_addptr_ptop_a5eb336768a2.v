(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_aaddr_arg_addptr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a5eb336768a2.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_aaddr_arg_addptr :
  forall ae am ba1 ba2,
    aaddr_arg (VA.State ae am) (BA_addptr ba1 ba2) = Ptop.
Proof.
  reflexivity.
Qed.

End CoqLoad_a5eb336768a2.
