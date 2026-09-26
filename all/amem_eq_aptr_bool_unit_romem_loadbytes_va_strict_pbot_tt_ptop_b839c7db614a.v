(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_loadbytes_Pbot
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b839c7db614a.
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
Lemma vd_loadbytes_Pbot :
  forall m rm,
    loadbytes m rm Pbot = if va_strict tt then Pbot else Ptop.
Proof.
  reflexivity.
Qed.

End CoqLoad_b839c7db614a.
