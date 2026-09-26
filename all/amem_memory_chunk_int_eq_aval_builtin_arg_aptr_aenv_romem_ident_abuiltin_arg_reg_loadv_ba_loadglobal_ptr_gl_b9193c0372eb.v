(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_abuiltin_arg_loadglobal
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b9193c0372eb.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_abuiltin_arg_loadglobal :
  forall ae am rm chunk id ofs,
    abuiltin_arg ae am rm (BA_loadglobal chunk id ofs) =
    loadv chunk rm am (Ptr (Gl id ofs)).
Proof.
  reflexivity.
Qed.

End CoqLoad_b9193c0372eb.
