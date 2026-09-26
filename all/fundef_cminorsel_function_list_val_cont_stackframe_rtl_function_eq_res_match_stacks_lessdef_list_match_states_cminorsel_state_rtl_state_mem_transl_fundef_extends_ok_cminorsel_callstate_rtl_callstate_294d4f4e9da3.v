(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_states_call_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_294d4f4e9da3.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_states_call_intro :
  forall f args targs k m tm cs tf,
    transl_fundef f = OK tf ->
    match_stacks k cs ->
    Val.lessdef_list args targs ->
    Mem.extends m tm ->
    match_states (CminorSel.Callstate f args k m)
                 (RTL.Callstate cs tf targs tm).
Proof.
  intros.
  eapply match_callstate; eauto.
Qed.

End CoqLoad_294d4f4e9da3.
