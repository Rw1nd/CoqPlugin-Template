(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_resolve_branch_cnot
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c2a08bc81461.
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
Lemma vd_resolve_branch_cnot :
  forall ab, resolve_branch (cnot ab) = option_map negb (resolve_branch ab).
Proof.
  intros ab; destruct ab; simpl; try reflexivity; destruct b; reflexivity.
Qed.

End CoqLoad_c2a08bc81461.
