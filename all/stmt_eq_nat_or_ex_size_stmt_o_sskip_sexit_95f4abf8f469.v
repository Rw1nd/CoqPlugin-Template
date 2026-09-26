(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_size_stmt_zero_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_95f4abf8f469.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_size_stmt_zero_cases :
  forall s,
    size_stmt s = 0%nat ->
    s = Sskip \/ exists n, s = Sexit n.
Proof.
  destruct s; simpl; intros H; try lia; eauto.
Qed.

End CoqLoad_95f4abf8f469.
