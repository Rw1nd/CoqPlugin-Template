(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_builtin_builtin_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d1dd6e19c08c.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_builtin_builtin_none :
  forall ae am rm name sg args res,
    lookup_builtin_function name sg = None ->
    transfer_builtin ae am rm (EF_builtin name sg) args res =
    transfer_builtin_default ae am rm args res.
Proof.
  intros. unfold transfer_builtin. rewrite H. reflexivity.
Qed.

End CoqLoad_d1dd6e19c08c.
