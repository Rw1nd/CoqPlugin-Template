(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_prog_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2c948cf3bed3.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_prog_intro :
  forall (p : CminorSel.program) (tp : RTL.program),
    match_program (fun cu f tf => transl_fundef f = OK tf) eq p tp ->
    match_prog p tp.
Proof.
  intros.
  exact H.
Qed.

End CoqLoad_2c948cf3bed3.
