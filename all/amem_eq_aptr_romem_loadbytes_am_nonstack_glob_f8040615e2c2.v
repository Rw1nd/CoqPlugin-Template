(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_loadbytes_Glob
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f8040615e2c2.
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
Lemma vd_loadbytes_Glob :
  forall m rm, loadbytes m rm Glob = am_nonstack m.
Proof.
  reflexivity.
Qed.

End CoqLoad_f8040615e2c2.
