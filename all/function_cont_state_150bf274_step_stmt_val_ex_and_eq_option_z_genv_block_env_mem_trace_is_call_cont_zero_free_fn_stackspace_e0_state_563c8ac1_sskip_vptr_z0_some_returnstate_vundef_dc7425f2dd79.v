(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: step_skip_call_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dc7425f2dd79.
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
Lemma step_skip_call_inv :
  forall f k sp e m t st',
    is_call_cont k ->
    step ge (State f Sskip k (Vptr sp Ptrofs.zero) e m) t st' ->
    exists m',
      Mem.free m sp 0 (fn_stackspace f) = Some m' /\
      t = E0 /\
      st' = Returnstate Vundef k m'.
Proof.
  intros.
  inversion H0; subst; try contradiction.
  eauto 10.
Qed.

End StepLemmas.
End CoqLoad_dc7425f2dd79.
