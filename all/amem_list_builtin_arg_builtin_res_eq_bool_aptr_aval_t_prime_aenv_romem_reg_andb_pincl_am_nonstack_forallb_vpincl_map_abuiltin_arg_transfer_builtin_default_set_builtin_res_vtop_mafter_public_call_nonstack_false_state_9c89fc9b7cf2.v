(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_builtin_default_public
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9c89fc9b7cf2.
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
Lemma va_transfer_builtin_default_public :
  forall ae am rm args res,
    (pincl (am_nonstack am) Nonstack &&
     forallb (fun av : aval => vpincl av Nonstack)
       (map (abuiltin_arg ae am rm) args)) = false ->
    transfer_builtin_default ae am rm args res =
    VA.State (set_builtin_res res Vtop ae) mafter_public_call.
Proof.
  intros. unfold transfer_builtin_default.
  rewrite (va_analyze_call_public am (map (abuiltin_arg ae am rm) args) H).
  reflexivity.
Qed.

End CoqLoad_9c89fc9b7cf2.
