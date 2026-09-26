(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_size_stmt_exit
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce1569c99f4a.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_size_stmt_exit :
  forall n,
    size_stmt (Sexit n) = 0%nat.
Proof.
  reflexivity.
Qed.

End CoqLoad_ce1569c99f4a.
