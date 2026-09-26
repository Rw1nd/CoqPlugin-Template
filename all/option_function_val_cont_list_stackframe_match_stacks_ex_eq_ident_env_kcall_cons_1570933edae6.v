(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_stacks_call_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1570933edae6.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_stacks_call_cons :
  forall optid (f : CminorSel.function) sp e k cs,
    match_stacks (Kcall optid f sp e k) cs ->
    exists sf cs', cs = sf :: cs'.
Proof.
  intros optid f sp e k cs H.
  inversion H; subst.
  eauto.
Qed.

End CoqLoad_1570933edae6.
