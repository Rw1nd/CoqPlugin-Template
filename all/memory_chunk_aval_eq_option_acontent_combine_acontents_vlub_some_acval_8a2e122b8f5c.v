(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_combine_acontents_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8a2e122b8f5c.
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
Lemma vd_combine_acontents_eq :
  forall chunk v1 v2,
    combine_acontents (Some (ACval chunk v1)) (Some (ACval chunk v2)) =
    Some (ACval chunk (vlub v1 v2)).
Proof.
  intros chunk v1 v2.
  unfold combine_acontents.
  destruct (chunk_eq chunk chunk); [reflexivity|contradiction].
Qed.

End CoqLoad_8a2e122b8f5c.
