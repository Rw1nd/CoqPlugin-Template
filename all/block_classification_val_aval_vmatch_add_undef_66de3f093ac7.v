(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_vmatch_add_undef
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_66de3f093ac7.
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
Lemma vd_vmatch_add_undef :
  forall bc v a, ValueDomain.vmatch bc v a -> ValueDomain.vmatch bc v (add_undef a).
Proof.
  intros bc v a H.
  inversion H; subst; simpl; try constructor; auto.
Qed.

End CoqLoad_66de3f093ac7.
