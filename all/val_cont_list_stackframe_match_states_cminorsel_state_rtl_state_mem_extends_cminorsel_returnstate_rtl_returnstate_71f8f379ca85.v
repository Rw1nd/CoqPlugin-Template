(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_states_return_mem_extends
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_71f8f379ca85.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_states_return_mem_extends :
  forall v k m cs tv tm,
    match_states (CminorSel.Returnstate v k m)
                 (RTL.Returnstate cs tv tm) ->
    Mem.extends m tm.
Proof.
  intros.
  inversion H; subst; auto.
Qed.

End CoqLoad_71f8f379ca85.
