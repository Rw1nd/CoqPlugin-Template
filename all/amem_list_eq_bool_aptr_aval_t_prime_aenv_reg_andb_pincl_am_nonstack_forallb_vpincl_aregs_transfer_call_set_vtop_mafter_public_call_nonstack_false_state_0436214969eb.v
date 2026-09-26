(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_call_public
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0436214969eb.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.

Lemma va_analyze_call_public :
  forall am aargs,
    (pincl (am_nonstack am) Nonstack &&
     forallb (fun av : aval => vpincl av Nonstack) aargs) = false ->
    analyze_call am aargs = (Vtop, mafter_public_call).
Proof.
  intros. unfold analyze_call. rewrite H. reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma va_transfer_call_public :
  forall ae am args res,
    (pincl (am_nonstack am) Nonstack &&
     forallb (fun av : aval => vpincl av Nonstack) (aregs ae args)) = false ->
    transfer_call ae am args res =
    VA.State (AE.set res Vtop ae) mafter_public_call.
Proof.
  intros. unfold transfer_call.
  rewrite (va_analyze_call_public am (aregs ae args) H).
  reflexivity.
Qed.

End CoqLoad_0436214969eb.
