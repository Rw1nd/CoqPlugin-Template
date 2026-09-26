(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_store_init_data_addrof
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7b97c7343a1f.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_store_init_data_addrof :
  forall ab p symb ofs,
    store_init_data ab p (Init_addrof symb ofs) =
    ablock_store Mptr ab p (Ptr (Gl symb ofs)).
Proof.
  reflexivity.
Qed.

End CoqLoad_7b97c7343a1f.
