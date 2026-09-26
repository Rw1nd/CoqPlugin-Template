(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_provenance_ntop1
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_07426441c920.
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
Lemma vd_provenance_ntop1 :
  forall x, provenance (ntop1 x) = provenance x.
Proof.
  intros x; unfold ntop1; destruct x; reflexivity.
Qed.

End CoqLoad_07426441c920.
