(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_mlub_nonstack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0132957677c0.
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
Lemma vd_mlub_nonstack :
  forall m1 m2,
    am_nonstack (mlub m1 m2) = plub (am_nonstack m1) (am_nonstack m2).
Proof.
  reflexivity.
Qed.

End CoqLoad_0132957677c0.
