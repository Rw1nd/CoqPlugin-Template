(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_abuiltin_arg_addptr_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e699e80a3e95.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_abuiltin_arg_addptr_true :
  forall ae am rm ba1 ba2,
    Archi.ptr64 = true ->
    abuiltin_arg ae am rm (BA_addptr ba1 ba2) =
    addl (abuiltin_arg ae am rm ba1) (abuiltin_arg ae am rm ba2).
Proof.
  intros. simpl. rewrite H. reflexivity.
Qed.

End CoqLoad_e699e80a3e95.
