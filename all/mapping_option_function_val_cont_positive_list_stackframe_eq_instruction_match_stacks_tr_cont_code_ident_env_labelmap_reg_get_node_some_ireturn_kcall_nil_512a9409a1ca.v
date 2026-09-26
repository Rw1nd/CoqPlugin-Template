(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_tr_cont_call_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_512a9409a1ca.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_tr_cont_call_intro :
  forall (c : RTL.code) (map : mapping) optid (f : CminorSel.function) sp e k
         ngoto nret rret cs,
    c ! nret = Some (Ireturn rret) ->
    match_stacks (Kcall optid f sp e k) cs ->
    tr_cont c map (Kcall optid f sp e k) nret nil ngoto nret rret cs.
Proof.
  intros.
  econstructor; eauto.
Qed.

End CoqLoad_512a9409a1ca.
