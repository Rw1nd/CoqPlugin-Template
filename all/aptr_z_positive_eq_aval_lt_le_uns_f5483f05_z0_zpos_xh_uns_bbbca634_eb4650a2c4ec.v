(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_uns_pos_le1
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eb4650a2c4ec.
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
Lemma vd_uns_pos_le1 :
  forall p n, 0 < n -> n <= 1 -> uns p n = Uns p 1.
Proof.
  intros p n H1 H2.
  unfold uns.
  destruct (zle n 0); [lia|].
  destruct (zle n 1); [reflexivity|lia].
Qed.

End CoqLoad_eb4650a2c4ec.
