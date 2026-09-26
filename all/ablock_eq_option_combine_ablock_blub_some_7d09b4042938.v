(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_combine_ablock_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7d09b4042938.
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
Lemma vd_combine_ablock_some :
  forall b1 b2, combine_ablock (Some b1) (Some b2) = Some (blub b1 b2).
Proof.
  reflexivity.
Qed.

End CoqLoad_7d09b4042938.
