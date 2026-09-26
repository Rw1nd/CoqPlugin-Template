(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_srange_IU
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6eacd05796c4.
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
Lemma vd_srange_IU :
  forall i, srange (IU i) = ssize i.
Proof.
  reflexivity.
Qed.

End CoqLoad_6eacd05796c4.
