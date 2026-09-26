(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_chunk_compat_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0f1d41390105.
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
Lemma vd_chunk_compat_sym :
  forall c1 c2, chunk_compat c1 c2 = chunk_compat c2 c1.
Proof.
  destruct c1; destruct c2; reflexivity.
Qed.

End CoqLoad_0f1d41390105.
