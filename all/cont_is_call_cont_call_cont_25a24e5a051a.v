(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: is_call_cont_call_cont
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_25a24e5a051a.
Require Import Recdef.

From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Events.

From compcert Require Import Values.

From compcert Require Import Memory.

From compcert Require Import Cminor.

From compcert Require Import Op.

From compcert Require Import Globalenvs.

From compcert Require Import Smallstep.

From compcert.backend Require Import CminorSel.

Require Import List.

Import ListNotations.


(* Extracted target lemma. *)
Lemma is_call_cont_call_cont :
  forall k, is_call_cont (call_cont k).
Proof.
  induction k; simpl; auto.
Qed.

End CoqLoad_25a24e5a051a.
