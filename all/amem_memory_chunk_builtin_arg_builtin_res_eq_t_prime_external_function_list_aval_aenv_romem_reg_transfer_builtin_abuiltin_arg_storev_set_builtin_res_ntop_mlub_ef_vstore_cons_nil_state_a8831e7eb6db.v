(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_builtin_vstore
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a8831e7eb6db.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_builtin_vstore :
  forall ae am rm chunk addr v res,
    transfer_builtin ae am rm (EF_vstore chunk) (addr :: v :: nil) res =
    let aaddr := abuiltin_arg ae am rm addr in
    let av := abuiltin_arg ae am rm v in
    let am' := storev chunk am aaddr av in
    VA.State (set_builtin_res res ntop ae) (mlub am am').
Proof.
  reflexivity.
Qed.

End CoqLoad_a8831e7eb6db.
