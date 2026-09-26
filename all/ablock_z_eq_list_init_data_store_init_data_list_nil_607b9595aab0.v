(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_store_init_data_list_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_607b9595aab0.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_store_init_data_list_nil :
  forall ab p,
    store_init_data_list ab p nil = ab.
Proof.
  reflexivity.
Qed.

End CoqLoad_607b9595aab0.
