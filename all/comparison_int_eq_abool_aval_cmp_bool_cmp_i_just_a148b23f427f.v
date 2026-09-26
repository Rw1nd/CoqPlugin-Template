(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_cmp_bool_I_I
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a148b23f427f.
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
Lemma vd_cmp_bool_I_I :
  forall c i j, cmp_bool c (I i) (I j) = Just (Int.cmp c i j).
Proof.
  reflexivity.
Qed.

End CoqLoad_a148b23f427f.
