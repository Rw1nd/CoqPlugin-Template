(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_lt_state_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d80889a187d3.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_lt_state_unfold :
  forall S1 S2,
    lt_state S1 S2 <-> lex_ord lt lt (measure_state S1) (measure_state S2).
Proof.
  intros.
  unfold lt_state.
  tauto.
Qed.

End CoqLoad_d80889a187d3.
