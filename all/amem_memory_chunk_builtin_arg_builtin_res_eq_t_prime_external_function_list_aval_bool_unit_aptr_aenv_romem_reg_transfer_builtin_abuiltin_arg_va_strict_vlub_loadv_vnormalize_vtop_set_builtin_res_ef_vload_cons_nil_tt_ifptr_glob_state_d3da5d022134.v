(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_builtin_vload
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d3da5d022134.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_builtin_vload :
  forall ae am rm chunk addr res,
    transfer_builtin ae am rm (EF_vload chunk) (addr :: nil) res =
    let aaddr := abuiltin_arg ae am rm addr in
    let a :=
      if va_strict tt
      then vlub (loadv chunk rm am aaddr) (vnormalize chunk (Ifptr Glob))
      else vnormalize chunk Vtop in
    VA.State (set_builtin_res res a ae) am.
Proof.
  reflexivity.
Qed.

End CoqLoad_d3da5d022134.
