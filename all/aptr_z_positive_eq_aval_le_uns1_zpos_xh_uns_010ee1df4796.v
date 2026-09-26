(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_uns1_le1
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_010ee1df4796.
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
Lemma vd_uns1_le1 :
  forall p n, n <= 1 -> uns1 p n = Uns p 1.
Proof.
  intros p n H.
  unfold uns1.
  destruct (zle n 1); [reflexivity|lia].
Qed.

End CoqLoad_010ee1df4796.
