(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_zero_ext_Uns
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ab6a0c70c9a9.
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
Lemma vd_zero_ext_Uns :
  forall n p m, zero_ext n (Uns p m) = uns p (Z.min m n).
Proof.
  reflexivity.
Qed.

End CoqLoad_ab6a0c70c9a9.
