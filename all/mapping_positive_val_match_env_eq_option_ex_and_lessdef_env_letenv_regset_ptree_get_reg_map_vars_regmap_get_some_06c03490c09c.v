(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_env_vars
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_06c03490c09c.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_env_vars :
  forall (map : mapping) e le rs id v,
    match_env map e le rs ->
    e ! id = Some v ->
    exists r, (map_vars map) ! id = Some r /\ Val.lessdef v (rs # r).
Proof.
  intros map e le rs id v Henv Hget.
  destruct Henv as [Hvars _].
  eauto.
Qed.

End CoqLoad_06c03490c09c.
