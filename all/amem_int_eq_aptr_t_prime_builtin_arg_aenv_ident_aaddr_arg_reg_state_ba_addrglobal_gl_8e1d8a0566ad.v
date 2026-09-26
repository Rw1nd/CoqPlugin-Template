(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_aaddr_arg_addrglobal
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8e1d8a0566ad.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_aaddr_arg_addrglobal :
  forall ae am id ofs,
    aaddr_arg (VA.State ae am) (BA_addrglobal id ofs) = Gl id ofs.
Proof.
  reflexivity.
Qed.

End CoqLoad_8e1d8a0566ad.
