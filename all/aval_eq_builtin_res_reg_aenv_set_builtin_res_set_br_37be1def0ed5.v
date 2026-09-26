(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_set_builtin_res_br
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_37be1def0ed5.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_set_builtin_res_br :
  forall r av ae,
    set_builtin_res (BR r) av ae = AE.set r av ae.
Proof.
  reflexivity.
Qed.

End CoqLoad_37be1def0ed5.
