(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_abuiltin_arg_loadstack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ef2109bb8d86.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_abuiltin_arg_loadstack :
  forall ae am rm chunk ofs,
    abuiltin_arg ae am rm (BA_loadstack chunk ofs) =
    loadv chunk rm am (Ptr (Stk ofs)).
Proof.
  reflexivity.
Qed.

End CoqLoad_ef2109bb8d86.
