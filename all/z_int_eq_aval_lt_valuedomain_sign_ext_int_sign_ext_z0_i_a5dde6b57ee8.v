(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_sign_ext_I
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a5dde6b57ee8.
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
Lemma vd_sign_ext_I :
  forall n i, 0 < n -> sign_ext n (I i) = I (Int.sign_ext n i).
Proof.
  intros n i H.
  unfold sign_ext.
  destruct (zle n 0); [lia|reflexivity].
Qed.

End CoqLoad_a5dde6b57ee8.
