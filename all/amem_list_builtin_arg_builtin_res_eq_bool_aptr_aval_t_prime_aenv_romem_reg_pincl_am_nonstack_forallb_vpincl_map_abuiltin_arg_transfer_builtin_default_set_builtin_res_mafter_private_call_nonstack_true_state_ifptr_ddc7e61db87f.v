(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_builtin_default_private
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ddc7e61db87f.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.

Lemma va_analyze_call_private :
  forall am aargs,
    pincl (am_nonstack am) Nonstack = true ->
    forallb (fun av : aval => vpincl av Nonstack) aargs = true ->
    analyze_call am aargs = (Ifptr Nonstack, mafter_private_call am).
Proof.
  intros. unfold analyze_call. rewrite H. rewrite H0. reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma va_transfer_builtin_default_private :
  forall ae am rm args res,
    pincl (am_nonstack am) Nonstack = true ->
    forallb (fun av : aval => vpincl av Nonstack)
      (map (abuiltin_arg ae am rm) args) = true ->
    transfer_builtin_default ae am rm args res =
    VA.State (set_builtin_res res (Ifptr Nonstack) ae) (mafter_private_call am).
Proof.
  intros. unfold transfer_builtin_default.
  rewrite (va_analyze_call_private am (map (abuiltin_arg ae am rm) args) H H0).
  reflexivity.
Qed.

End CoqLoad_ddc7e61db87f.
