(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_states_return_lessdef
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_099824a38326.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_states_return_lessdef :
  forall v k m cs tv tm,
    match_states (CminorSel.Returnstate v k m)
                 (RTL.Returnstate cs tv tm) ->
    Val.lessdef v tv.
Proof.
  intros.
  inversion H; subst; auto.
Qed.

End CoqLoad_099824a38326.
