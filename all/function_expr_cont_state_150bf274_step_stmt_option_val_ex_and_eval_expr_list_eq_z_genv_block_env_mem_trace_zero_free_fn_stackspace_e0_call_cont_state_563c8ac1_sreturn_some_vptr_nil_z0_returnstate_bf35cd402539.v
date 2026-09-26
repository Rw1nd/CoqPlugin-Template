(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: step_return_1_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bf35cd402539.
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
Lemma step_return_1_inv :
  forall f a k sp e m t st',
    step ge (State f (Sreturn (Some a)) k (Vptr sp Ptrofs.zero) e m) t st' ->
    exists v, exists m',
      eval_expr ge (Vptr sp Ptrofs.zero) e m nil a v /\
      Mem.free m sp 0 (fn_stackspace f) = Some m' /\
      t = E0 /\
      st' = Returnstate v (call_cont k) m'.
Proof.
  intros.
  inversion H; subst.
  eauto 12.
Qed.

End StepLemmas.
End CoqLoad_bf35cd402539.
