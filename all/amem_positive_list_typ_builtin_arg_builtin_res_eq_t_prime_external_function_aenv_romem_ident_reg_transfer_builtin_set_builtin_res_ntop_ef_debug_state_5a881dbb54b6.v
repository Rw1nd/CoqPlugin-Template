(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_builtin_debug
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5a881dbb54b6.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_builtin_debug :
  forall ae am rm x y z args res,
    transfer_builtin ae am rm (EF_debug x y z) args res =
    VA.State (set_builtin_res res ntop ae) am.
Proof.
  reflexivity.
Qed.

End CoqLoad_5a881dbb54b6.
