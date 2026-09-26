(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_builtin_default_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f16bd8a7adb5.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_builtin_default_eq :
  forall ae am rm args res,
    transfer_builtin_default ae am rm args res =
    let (av, am') := analyze_call am (map (abuiltin_arg ae am rm) args) in
    VA.State (set_builtin_res res av ae) am'.
Proof.
  reflexivity.
Qed.

End CoqLoad_f16bd8a7adb5.
