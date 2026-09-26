(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_sign_ext_nonpos
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_00998d3b1cb4.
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
Lemma vd_sign_ext_nonpos :
  forall n v, n <= 0 -> sign_ext n v = Uns (provenance v) 0.
Proof.
  intros n v H.
  unfold sign_ext.
  destruct (zle n 0); [reflexivity|lia].
Qed.

End CoqLoad_00998d3b1cb4.
