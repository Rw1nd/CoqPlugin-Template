(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_areg_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4541152f87e9.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_areg_eq :
  forall ae r,
    areg ae r = AE.get r ae.
Proof.
  reflexivity.
Qed.

End CoqLoad_4541152f87e9.
