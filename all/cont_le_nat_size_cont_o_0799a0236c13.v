(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_size_cont_nonneg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0799a0236c13.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_size_cont_nonneg :
  forall k,
    (0 <= size_cont k)%nat.
Proof.
  intros.
  lia.
Qed.

End CoqLoad_0799a0236c13.
