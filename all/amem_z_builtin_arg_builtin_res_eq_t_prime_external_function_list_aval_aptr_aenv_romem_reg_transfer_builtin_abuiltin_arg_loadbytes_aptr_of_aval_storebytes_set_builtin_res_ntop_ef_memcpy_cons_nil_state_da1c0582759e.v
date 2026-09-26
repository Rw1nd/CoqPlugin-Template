(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_builtin_memcpy
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_da1c0582759e.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_builtin_memcpy :
  forall ae am rm sz al dst src res,
    transfer_builtin ae am rm (EF_memcpy sz al) (dst :: src :: nil) res =
    let adst := abuiltin_arg ae am rm dst in
    let asrc := abuiltin_arg ae am rm src in
    let p := loadbytes am rm (aptr_of_aval asrc) in
    let am' := storebytes am (aptr_of_aval adst) sz p in
    VA.State (set_builtin_res res ntop ae) am'.
Proof.
  reflexivity.
Qed.

End CoqLoad_da1c0582759e.
