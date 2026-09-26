(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_mlub_top
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_20d6b5d7ec22.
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
Lemma vd_mlub_top :
  forall m1 m2,
    am_top (mlub m1 m2) = plub (am_top m1) (am_top m2).
Proof.
  reflexivity.
Qed.

End CoqLoad_20d6b5d7ec22.
