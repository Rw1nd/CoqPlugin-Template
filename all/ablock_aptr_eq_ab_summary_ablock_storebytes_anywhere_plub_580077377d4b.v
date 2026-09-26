(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_ablock_storebytes_anywhere_summary
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_580077377d4b.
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
Lemma vd_ablock_storebytes_anywhere_summary :
  forall ab p,
    ab_summary (ablock_storebytes_anywhere ab p) = plub p (ab_summary ab).
Proof.
  reflexivity.
Qed.

End CoqLoad_580077377d4b.
