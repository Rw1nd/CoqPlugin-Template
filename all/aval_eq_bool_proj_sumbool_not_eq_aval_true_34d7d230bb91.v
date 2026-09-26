(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_eq_aval_refl_bool
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_34d7d230bb91.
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
Lemma vd_eq_aval_refl_bool :
  forall v, proj_sumbool (eq_aval v v) = true.
Proof.
  intros v.
  destruct (eq_aval v v); [reflexivity|contradiction].
Qed.

End CoqLoad_34d7d230bb91.
