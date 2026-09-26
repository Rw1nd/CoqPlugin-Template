(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_env_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3a8239fa671f.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_env_intro :
  forall (map : mapping) e le rs,
    (forall id v,
        e ! id = Some v ->
        exists r, (map_vars map) ! id = Some r /\ Val.lessdef v (rs # r)) ->
    Val.lessdef_list le (rs ## (map_letvars map)) ->
    match_env map e le rs.
Proof.
  intros.
  constructor; auto.
Qed.

End CoqLoad_3a8239fa671f.
