(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: final_state_no_step
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8e7e6ca2ef6a.
Require Import Recdef.

From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Events.

From compcert Require Import Values.

From compcert Require Import Memory.

From compcert Require Import Cminor.

From compcert Require Import Op.

From compcert Require Import Globalenvs.

From compcert Require Import Smallstep.

From compcert.backend Require Import CminorSel.

Require Import List.

Import ListNotations.

Section EvalLemmas.

Variable ge: genv.

Variable sp: val.

Variable e: env.

Variable m: mem.

End EvalLemmas.

Section StepLemmas.

Variable ge: genv.

Lemma step_returnstate_Kstop_absurd :
  forall v m t st',
    ~ step ge (Returnstate v Kstop m) t st'.
Proof.
  intros v m t st' H.
  inversion H.
Qed.


(* Extracted target lemma. *)
Lemma final_state_no_step :
  forall st r t st',
    final_state st r ->
    ~ step ge st t st'.
Proof.
  intros st r t st' Hfinal.
  inversion Hfinal; subst.
  apply step_returnstate_Kstop_absurd.
Qed.

End StepLemmas.
End CoqLoad_8e7e6ca2ef6a.
