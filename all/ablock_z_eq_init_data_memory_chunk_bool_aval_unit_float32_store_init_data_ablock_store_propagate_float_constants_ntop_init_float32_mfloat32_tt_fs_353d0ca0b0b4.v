(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_store_init_data_float32
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_353d0ca0b0b4.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_store_init_data_float32 :
  forall ab p n,
    store_init_data ab p (Init_float32 n) =
    ablock_store Mfloat32 ab p
      (if propagate_float_constants tt then FS n else ntop).
Proof.
  reflexivity.
Qed.

End CoqLoad_353d0ca0b0b4.
