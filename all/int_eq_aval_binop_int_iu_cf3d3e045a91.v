(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_binop_int_IU_IU
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cf3d3e045a91.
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
Lemma vd_binop_int_IU_IU :
  forall sem i j, binop_int sem (IU i) (IU j) = IU (sem i j).
Proof.
  reflexivity.
Qed.

End CoqLoad_cf3d3e045a91.
