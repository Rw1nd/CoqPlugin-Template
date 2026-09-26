(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_cmp_different_blocks_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ba443c2ad116.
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
Lemma vd_cmp_different_blocks_other :
  forall c,
    c <> Ceq ->
    c <> Cne ->
    cmp_different_blocks c = if va_strict tt then Bnone else Btop.
Proof.
  intros c H1 H2; destruct c; simpl; try contradiction; reflexivity.
Qed.

End CoqLoad_ba443c2ad116.
