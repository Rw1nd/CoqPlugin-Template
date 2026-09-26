(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_tr_cont_seq_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c8adbcc18094.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_tr_cont_seq_intro :
  forall (c : RTL.code) (map : mapping) s k nd n nexits ngoto nret rret cs,
    tr_stmt c map s nd n nexits ngoto nret rret ->
    tr_cont c map k n nexits ngoto nret rret cs ->
    tr_cont c map (Kseq s k) nd nexits ngoto nret rret cs.
Proof.
  intros.
  econstructor; eauto.
Qed.

End CoqLoad_c8adbcc18094.
