(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_binop_single_FS_FS
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_83a9f34f5a33.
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
Lemma vd_binop_single_FS_FS :
  forall sem f g, binop_single sem (FS f) (FS g) = FS (sem f g).
Proof.
  reflexivity.
Qed.

End CoqLoad_83a9f34f5a33.
