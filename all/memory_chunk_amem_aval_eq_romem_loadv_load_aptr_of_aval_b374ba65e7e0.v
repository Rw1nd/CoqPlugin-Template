(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_loadv_eq_load
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b374ba65e7e0.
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
Lemma vd_loadv_eq_load :
  forall chunk rm m addr,
    loadv chunk rm m addr = load chunk rm m (aptr_of_aval addr).
Proof.
  reflexivity.
Qed.

End CoqLoad_b374ba65e7e0.
