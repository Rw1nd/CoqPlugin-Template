(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_minit_stack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_74de0d54eac3.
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
Lemma vd_minit_stack :
  forall p, am_stack (minit p) = ablock_init p.
Proof.
  reflexivity.
Qed.

End CoqLoad_74de0d54eac3.
