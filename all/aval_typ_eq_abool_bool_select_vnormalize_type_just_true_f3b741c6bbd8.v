(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_select_Just_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f3b741c6bbd8.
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
Lemma vd_select_Just_true :
  forall x y ty, select (Just true) x y ty = vnormalize_type ty x.
Proof.
  reflexivity.
Qed.

End CoqLoad_f3b741c6bbd8.
