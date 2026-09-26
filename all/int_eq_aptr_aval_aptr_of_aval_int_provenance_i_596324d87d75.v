(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_aptr_of_aval_I
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_596324d87d75.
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
Lemma vd_aptr_of_aval_I :
  forall i, aptr_of_aval (I i) = int_provenance i.
Proof.
  reflexivity.
Qed.

End CoqLoad_596324d87d75.
