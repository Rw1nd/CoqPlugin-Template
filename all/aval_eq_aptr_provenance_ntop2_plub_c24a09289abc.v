(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_provenance_ntop2
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c24a09289abc.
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
Lemma vd_provenance_ntop2 :
  forall x y, provenance (ntop2 x y) = plub (provenance x) (provenance y).
Proof.
  intros x y; unfold ntop2; reflexivity.
Qed.

End CoqLoad_c24a09289abc.
