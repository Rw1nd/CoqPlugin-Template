(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_analyze_call_public
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_214d323cef38.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_analyze_call_public :
  forall am aargs,
    (pincl (am_nonstack am) Nonstack &&
     forallb (fun av : aval => vpincl av Nonstack) aargs) = false ->
    analyze_call am aargs = (Vtop, mafter_public_call).
Proof.
  intros. unfold analyze_call. rewrite H. reflexivity.
Qed.

End CoqLoad_214d323cef38.
