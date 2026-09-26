(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_sgn_le8
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_804314f28ea9.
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
Lemma vd_sgn_le8 :
  forall p n, n <= 8 -> sgn p n = Sgn p 8.
Proof.
  intros p n H.
  unfold sgn.
  destruct (zle n 8); [reflexivity|lia].
Qed.

End CoqLoad_804314f28ea9.
