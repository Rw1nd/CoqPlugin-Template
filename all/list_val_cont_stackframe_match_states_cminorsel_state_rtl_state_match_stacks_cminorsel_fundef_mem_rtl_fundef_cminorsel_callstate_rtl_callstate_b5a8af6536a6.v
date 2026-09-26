(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_states_call_stack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b5a8af6536a6.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_states_call_stack :
  forall f args k m cs tf targs tm,
    match_states (CminorSel.Callstate f args k m)
                 (RTL.Callstate cs tf targs tm) ->
    match_stacks k cs.
Proof.
  intros.
  inversion H; subst; auto.
Qed.

End CoqLoad_b5a8af6536a6.
