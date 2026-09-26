(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_storev_eq_store
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2a3ff8366579.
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
Lemma vd_storev_eq_store :
  forall chunk m addr v,
    storev chunk m addr v = store chunk m (aptr_of_aval addr) v.
Proof.
  reflexivity.
Qed.

End CoqLoad_2a3ff8366579.
