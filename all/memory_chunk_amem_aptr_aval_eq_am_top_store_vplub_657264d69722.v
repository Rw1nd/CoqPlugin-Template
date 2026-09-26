(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_store_top_summary
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_657264d69722.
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
Lemma vd_store_top_summary :
  forall chunk m p av,
    am_top (store chunk m p av) = vplub av (am_top m).
Proof.
  reflexivity.
Qed.

End CoqLoad_657264d69722.
