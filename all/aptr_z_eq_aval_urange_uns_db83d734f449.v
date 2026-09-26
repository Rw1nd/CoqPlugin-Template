(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_urange_Uns
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_db83d734f449.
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
Lemma vd_urange_Uns :
  forall p n, urange (Uns p n) = n.
Proof.
  reflexivity.
Qed.

End CoqLoad_db83d734f449.
