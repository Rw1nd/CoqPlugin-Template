(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_floatofsingle_FS
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_904cd541955f.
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
Lemma vd_floatofsingle_FS :
  forall f, floatofsingle (FS f) = F (Float.of_single f).
Proof.
  reflexivity.
Qed.

End CoqLoad_904cd541955f.
