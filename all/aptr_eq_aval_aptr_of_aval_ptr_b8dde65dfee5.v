(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_aptr_of_aval_Ptr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b8dde65dfee5.
From Coq Require Import FunInd Zwf.

From compcert Require Import Coqlib Maps Zbits Integers Floats Lattice.

From compcert Require Import Compopts AST.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers RTL.

From compcert Require Import Conventions1.

Require Import Lia.

From compcert Require Import ValueDomain.

Import AVal.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma vd_aptr_of_aval_Ptr :
  forall p, aptr_of_aval (Ptr p) = p.
Proof.
  reflexivity.
Qed.

End CoqLoad_b8dde65dfee5.
