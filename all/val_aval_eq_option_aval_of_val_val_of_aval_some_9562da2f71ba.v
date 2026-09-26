(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_val_of_aval_of_val_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9562da2f71ba.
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
Lemma vd_val_of_aval_of_val_inv :
  forall v a, aval_of_val v = Some a -> val_of_aval a = v.
Proof.
  intros v a H.
  destruct v; simpl in H; try discriminate; inversion H; reflexivity.
Qed.

End CoqLoad_9562da2f71ba.
