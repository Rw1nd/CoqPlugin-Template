(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_states_call_lessdef
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b7e603976ff0.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_states_call_lessdef :
  forall f args k m cs tf targs tm,
    match_states (CminorSel.Callstate f args k m)
                 (RTL.Callstate cs tf targs tm) ->
    Val.lessdef_list args targs.
Proof.
  intros.
  inversion H; subst; auto.
Qed.

End CoqLoad_b7e603976ff0.
