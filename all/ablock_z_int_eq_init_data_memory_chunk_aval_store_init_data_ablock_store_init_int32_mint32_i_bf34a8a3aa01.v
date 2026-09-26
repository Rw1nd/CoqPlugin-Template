(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_store_init_data_int32
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bf34a8a3aa01.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_store_init_data_int32 :
  forall ab p n,
    store_init_data ab p (Init_int32 n) =
    ablock_store Mint32 ab p (I n).
Proof.
  reflexivity.
Qed.

End CoqLoad_bf34a8a3aa01.
