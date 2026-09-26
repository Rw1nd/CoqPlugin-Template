(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_builtin_annot_val
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_33599278d333.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_builtin_annot_val :
  forall ae am rm x y z v res,
    transfer_builtin ae am rm (EF_annot_val x y z) (v :: nil) res =
    let av := abuiltin_arg ae am rm v in
    VA.State (set_builtin_res res av ae) am.
Proof.
  reflexivity.
Qed.

End CoqLoad_33599278d333.
