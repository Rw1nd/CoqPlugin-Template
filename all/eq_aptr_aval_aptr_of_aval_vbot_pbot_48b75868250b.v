(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_aptr_of_aval_Vbot
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_48b75868250b.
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
Lemma vd_aptr_of_aval_Vbot :
  aptr_of_aval Vbot = Pbot.
Proof.
  reflexivity.
Qed.

End CoqLoad_48b75868250b.
