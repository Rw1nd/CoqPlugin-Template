(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer'_bot
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e7acb42c1df1.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer'_bot :
  forall f lastuses rm pc,
    transfer' f lastuses rm pc VA.Bot = VA.Bot.
Proof.
  reflexivity.
Qed.

End CoqLoad_e7acb42c1df1.
