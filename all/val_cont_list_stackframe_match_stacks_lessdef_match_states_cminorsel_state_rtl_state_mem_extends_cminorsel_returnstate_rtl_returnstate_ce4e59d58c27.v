(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_states_return_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce4e59d58c27.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_states_return_intro :
  forall v tv k m tm cs,
    match_stacks k cs ->
    Val.lessdef v tv ->
    Mem.extends m tm ->
    match_states (CminorSel.Returnstate v k m)
                 (RTL.Returnstate cs tv tm).
Proof.
  intros.
  eapply match_returnstate; eauto.
Qed.

End CoqLoad_ce4e59d58c27.
