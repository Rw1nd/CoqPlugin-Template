(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_sgn_between_9_16
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_47edfd99174d.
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
Lemma vd_sgn_between_9_16 :
  forall p n, 8 < n -> n <= 16 -> sgn p n = Sgn p 16.
Proof.
  intros p n H1 H2.
  unfold sgn.
  destruct (zle n 8); [lia|].
  destruct (zle n 16); [reflexivity|lia].
Qed.

End CoqLoad_47edfd99174d.
