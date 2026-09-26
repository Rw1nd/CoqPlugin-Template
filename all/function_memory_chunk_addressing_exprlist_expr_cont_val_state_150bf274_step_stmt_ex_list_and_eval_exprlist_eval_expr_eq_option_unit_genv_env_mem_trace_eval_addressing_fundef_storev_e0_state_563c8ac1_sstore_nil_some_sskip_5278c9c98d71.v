(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: step_store_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5278c9c98d71.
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
Lemma step_store_inv :
  forall f chunk addr al b k sp e m t st',
    step ge (State f (Sstore chunk addr al b) k sp e m) t st' ->
    exists vl, exists v, exists vaddr, exists m',
      eval_exprlist ge sp e m nil al vl /\
      eval_expr ge sp e m nil b v /\
      eval_addressing ge sp addr vl = Some vaddr /\
      Mem.storev chunk m vaddr v = Some m' /\
      t = E0 /\
      st' = State f Sskip k sp e m'.
Proof.
  intros.
  inversion H; subst.
  eauto 12.
Qed.

End StepLemmas.
End CoqLoad_5278c9c98d71.
