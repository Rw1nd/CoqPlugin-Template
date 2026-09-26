(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer'_state_with_lastuse
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5560266103e9.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer'_state_with_lastuse :
  forall f lastuses rm pc ae am ae' am' regs,
    lastuses ! pc = Some regs ->
    transfer f rm pc ae am = VA.State ae' am' ->
    transfer' f lastuses rm pc (VA.State ae am) =
    VA.State (eforget regs ae') am'.
Proof.
  intros. unfold transfer'. rewrite H0. rewrite H. reflexivity.
Qed.

End CoqLoad_5560266103e9.
