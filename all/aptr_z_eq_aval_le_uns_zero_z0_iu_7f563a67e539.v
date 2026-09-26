(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_uns_nonpos_zero
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7f563a67e539.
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
Lemma vd_uns_nonpos_zero :
  forall p n, n <= 0 -> uns p n = IU Int.zero.
Proof.
  intros p n H.
  unfold uns.
  destruct (zle n 0); [reflexivity|lia].
Qed.

End CoqLoad_7f563a67e539.
