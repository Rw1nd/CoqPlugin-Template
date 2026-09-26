(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_cmplu_bool_L_L
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bb420acb4b20.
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
Lemma vd_cmplu_bool_L_L :
  forall c i j, cmplu_bool c (L i) (L j) = Just (Int64.cmpu c i j).
Proof.
  reflexivity.
Qed.

End CoqLoad_bb420acb4b20.
