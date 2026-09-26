(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_blub_summary
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_38ad372a5d6a.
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
Lemma vd_blub_summary :
  forall ab1 ab2,
    ab_summary (blub ab1 ab2) = plub (ab_summary ab1) (ab_summary ab2).
Proof.
  reflexivity.
Qed.

End CoqLoad_38ad372a5d6a.
