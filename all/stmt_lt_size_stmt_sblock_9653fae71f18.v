(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_size_stmt_block_body_lt
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9653fae71f18.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_size_stmt_block_body_lt :
  forall s,
    (size_stmt s < size_stmt (Sblock s))%nat.
Proof.
  intros.
  simpl.
  lia.
Qed.

End CoqLoad_9653fae71f18.
