(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_mafter_private_call_glob
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ab9af9b7ab07.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_mafter_private_call_glob :
  forall am,
    am_glob (mafter_private_call am) = PTree.empty ablock.
Proof.
  reflexivity.
Qed.

End CoqLoad_ab9af9b7ab07.
