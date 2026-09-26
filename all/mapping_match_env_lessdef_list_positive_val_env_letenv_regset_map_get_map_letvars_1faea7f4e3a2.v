(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_env_letvars
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1faea7f4e3a2.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_env_letvars :
  forall (map : mapping) e le rs,
    match_env map e le rs ->
    Val.lessdef_list le (rs ## (map_letvars map)).
Proof.
  intros map e le rs Henv.
  destruct Henv as [_ Hletvars].
  exact Hletvars.
Qed.

End CoqLoad_1faea7f4e3a2.
