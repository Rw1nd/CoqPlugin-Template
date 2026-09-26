(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_measure_state_callstate
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_75277c6d75bf.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_measure_state_callstate :
  forall f args k m,
    measure_state (CminorSel.Callstate f args k m) = (0%nat, 0%nat).
Proof.
  reflexivity.
Qed.

End CoqLoad_75277c6d75bf.
