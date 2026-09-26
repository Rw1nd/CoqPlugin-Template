(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_analyze_call_private
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ca603f3417d9.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_analyze_call_private :
  forall am aargs,
    pincl (am_nonstack am) Nonstack = true ->
    forallb (fun av : aval => vpincl av Nonstack) aargs = true ->
    analyze_call am aargs = (Ifptr Nonstack, mafter_private_call am).
Proof.
  intros. unfold analyze_call. rewrite H. rewrite H0. reflexivity.
Qed.

End CoqLoad_ca603f3417d9.
