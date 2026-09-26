(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_load_Ptop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d172a0e22466.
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
Lemma vd_load_Ptop :
  forall chunk rm m,
    load chunk rm m Ptop = vnormalize chunk (Ifptr (am_top m)).
Proof.
  reflexivity.
Qed.

End CoqLoad_d172a0e22466.
