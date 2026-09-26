(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_icond
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_231ab5d65e4f.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_icond :
  forall f rm pc ae am cond args s1 s2,
    (f.(fn_code)) ! pc = Some (Icond cond args s1 s2) ->
    transfer f rm pc ae am = VA.State ae am.
Proof.
  intros. unfold transfer. rewrite H. reflexivity.
Qed.

End CoqLoad_231ab5d65e4f.
