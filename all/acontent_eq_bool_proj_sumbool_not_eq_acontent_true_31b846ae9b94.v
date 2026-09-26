(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_eq_acontent_refl_bool
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_31b846ae9b94.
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
Lemma vd_eq_acontent_refl_bool :
  forall c, proj_sumbool (eq_acontent c c) = true.
Proof.
  intros c.
  destruct (eq_acontent c c); [reflexivity|contradiction].
Qed.

End CoqLoad_31b846ae9b94.
