(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_set_builtin_res_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_39fa139cabc0.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_set_builtin_res_none :
  forall av ae,
    set_builtin_res BR_none av ae = ae.
Proof.
  reflexivity.
Qed.

End CoqLoad_39fa139cabc0.
