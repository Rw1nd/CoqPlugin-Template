(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_abuiltin_arg_float
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0b00713f8bc8.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_abuiltin_arg_float :
  forall ae am rm n,
    abuiltin_arg ae am rm (BA_float n) = F n.
Proof.
  reflexivity.
Qed.

End CoqLoad_0b00713f8bc8.
