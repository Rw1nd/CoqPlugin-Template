(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_stacks_nil_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a0e8dd414a96.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_stacks_nil_inv :
  forall k,
    match_stacks k nil ->
    k = Kstop.
Proof.
  intros k H.
  inversion H; subst; auto.
Qed.

End CoqLoad_a0e8dd414a96.
