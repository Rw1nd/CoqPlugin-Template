(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: step_external_function_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c3f9791cdb57.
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


(* Extracted target lemma. *)
Lemma step_external_function_inv :
  forall ef vargs k m t st',
    step ge (Callstate (External ef) vargs k m) t st' ->
    exists vres, exists m',
      external_call ef ge vargs m t vres m' /\
      st' = Returnstate vres k m'.
Proof.
  intros.
  inversion H; subst.
  eauto 10.
Qed.

End StepLemmas.
End CoqLoad_c3f9791cdb57.
