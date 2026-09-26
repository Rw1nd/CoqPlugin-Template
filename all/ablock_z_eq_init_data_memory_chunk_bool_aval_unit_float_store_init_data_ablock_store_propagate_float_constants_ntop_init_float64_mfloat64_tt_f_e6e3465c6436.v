(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_store_init_data_float64
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e6e3465c6436.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_store_init_data_float64 :
  forall ab p n,
    store_init_data ab p (Init_float64 n) =
    ablock_store Mfloat64 ab p
      (if propagate_float_constants tt then F n else ntop).
Proof.
  reflexivity.
Qed.

End CoqLoad_e6e3465c6436.
