(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_singleoflongu_L
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eae2ae544b7c.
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
Lemma vd_singleoflongu_L :
  forall i, singleoflongu (L i) = FS (Float32.of_longu i).
Proof.
  reflexivity.
Qed.

End CoqLoad_eae2ae544b7c.
