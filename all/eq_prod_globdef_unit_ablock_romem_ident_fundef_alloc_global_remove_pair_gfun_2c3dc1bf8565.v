(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_alloc_global_fun
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2c3dc1bf8565.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_alloc_global_fun :
  forall rm id f,
    alloc_global rm (id, Gfun f) = PTree.remove id rm.
Proof.
  reflexivity.
Qed.

End CoqLoad_2c3dc1bf8565.
