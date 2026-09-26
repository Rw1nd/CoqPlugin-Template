(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_size_stmt_if_right_lt
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_77661da31281.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_size_stmt_if_right_lt :
  forall c s1 s2,
    (size_stmt s2 < size_stmt (Sifthenelse c s1 s2))%nat.
Proof.
  intros.
  simpl.
  lia.
Qed.

End CoqLoad_77661da31281.
