(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_stacks_call_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4a72f05b5339.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_stacks_call_intro :
  forall optid (f : CminorSel.function) sp e k r (tf : RTL.function) n rs cs
         (map : mapping) nexits ngoto nret rret,
    map_wf map ->
    tr_fun tf map f ngoto nret rret ->
    match_env map e nil rs ->
    reg_map_ok map r optid ->
    tr_cont tf.(fn_code) map k n nexits ngoto nret rret cs ->
    match_stacks (Kcall optid f sp e k) (Stackframe r tf sp n rs :: cs).
Proof.
  intros.
  econstructor; eauto.
Qed.

End CoqLoad_4a72f05b5339.
