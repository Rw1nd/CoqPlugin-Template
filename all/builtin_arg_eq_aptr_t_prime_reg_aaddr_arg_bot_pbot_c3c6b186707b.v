(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_aaddr_arg_bot
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c3c6b186707b.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_aaddr_arg_bot :
  forall ba,
    aaddr_arg VA.Bot ba = Pbot.
Proof.
  reflexivity.
Qed.

End CoqLoad_c3c6b186707b.
