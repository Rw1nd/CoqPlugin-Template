(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_builtin_builtin_some_eval_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7c99bc708595.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_builtin_builtin_some_eval_some :
  forall ae am rm name sg bf args res av,
    lookup_builtin_function name sg = Some bf ->
    eval_static_builtin_function ae am rm bf args = Some av ->
    transfer_builtin ae am rm (EF_builtin name sg) args res =
    VA.State (set_builtin_res res av ae) am.
Proof.
  intros. unfold transfer_builtin. rewrite H. rewrite H0. reflexivity.
Qed.

End CoqLoad_7c99bc708595.
