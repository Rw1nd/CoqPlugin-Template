(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_aaddressing_state
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_789ca0324f14.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_aaddressing_state :
  forall ae am addr args,
    aaddressing (VA.State ae am) addr args =
    aptr_of_aval (eval_static_addressing addr (aregs ae args)).
Proof.
  reflexivity.
Qed.

End CoqLoad_789ca0324f14.
