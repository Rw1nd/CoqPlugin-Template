(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_cmpfs_bool_FS_FS
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9812c1edb1d9.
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
Lemma vd_cmpfs_bool_FS_FS :
  forall c f g, cmpfs_bool c (FS f) (FS g) = Just (Float32.cmp c f g).
Proof.
  reflexivity.
Qed.

End CoqLoad_9812c1edb1d9.
