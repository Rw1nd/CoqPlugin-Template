(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_stacks_stop_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cd11193c9b67.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.

Lemma user_match_stacks_stop_inv :
  forall cs,
    match_stacks Kstop cs ->
    cs = nil.
Proof.
  intros cs H.
  inversion H; subst; auto.
Qed.


(* Extracted target lemma. *)
Lemma user_match_stacks_stop_iff :
  forall cs,
    match_stacks Kstop cs <-> cs = nil.
Proof.
  intros cs.
  split.
  - apply user_match_stacks_stop_inv.
  - intros; subst; constructor.
Qed.

End CoqLoad_cd11193c9b67.
