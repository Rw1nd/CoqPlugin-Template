(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_store_init_data_list_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8b11a35fc6e0.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_store_init_data_list_cons :
  forall ab p id idl,
    store_init_data_list ab p (id :: idl) =
    store_init_data_list (store_init_data ab p id) (p + init_data_size id) idl.
Proof.
  reflexivity.
Qed.

End CoqLoad_8b11a35fc6e0.
