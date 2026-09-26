(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_cmp_bool_IU_IU
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e76a8c38a6aa.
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
Lemma vd_cmp_bool_IU_IU :
  forall c i j, cmp_bool c (IU i) (IU j) = Maybe (Int.cmp c i j).
Proof.
  reflexivity.
Qed.

End CoqLoad_e76a8c38a6aa.
