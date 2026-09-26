(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_icall
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e083ba5f58eb.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_icall :
  forall f rm pc ae am sg ros args res s,
    (f.(fn_code)) ! pc = Some (Icall sg ros args res s) ->
    transfer f rm pc ae am = transfer_call ae am args res.
Proof.
  intros. unfold transfer. rewrite H. reflexivity.
Qed.

End CoqLoad_e083ba5f58eb.
