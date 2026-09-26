(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_resolve_branch_Just
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ede497f8d804.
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
Lemma vd_resolve_branch_Just :
  forall b, resolve_branch (Just b) = Some b.
Proof.
  reflexivity.
Qed.

End CoqLoad_ede497f8d804.
