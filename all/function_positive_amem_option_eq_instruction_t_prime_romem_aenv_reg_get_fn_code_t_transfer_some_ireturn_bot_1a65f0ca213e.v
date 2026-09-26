(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_ireturn
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1a65f0ca213e.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_ireturn :
  forall f rm pc ae am arg,
    (f.(fn_code)) ! pc = Some (Ireturn arg) ->
    transfer f rm pc ae am = VA.Bot.
Proof.
  intros. unfold transfer. rewrite H. reflexivity.
Qed.

End CoqLoad_1a65f0ca213e.
