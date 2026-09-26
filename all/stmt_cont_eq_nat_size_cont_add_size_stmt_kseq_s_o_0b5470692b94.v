(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_size_cont_Kseq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0b5470692b94.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_size_cont_Kseq :
  forall s k,
    size_cont (Kseq s k) = Nat.add (Nat.add (size_stmt s) (size_cont k)) 1.
Proof.
  reflexivity.
Qed.

End CoqLoad_0b5470692b94.
