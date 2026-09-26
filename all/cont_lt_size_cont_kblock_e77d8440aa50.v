(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_size_cont_Kblock_gt
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e77d8440aa50.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_size_cont_Kblock_gt :
  forall k,
    (size_cont k < size_cont (Kblock k))%nat.
Proof.
  intros.
  simpl.
  lia.
Qed.

End CoqLoad_e77d8440aa50.
