(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: step_assign_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f0295a06d6fb.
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
Lemma step_assign_inv :
  forall f id a k sp e m t st',
    step ge (State f (Sassign id a) k sp e m) t st' ->
    exists v,
      eval_expr ge sp e m nil a v /\
      t = E0 /\
      st' = State f Sskip k sp (PTree.set id v e) m.
Proof.
  intros.
  inversion H; subst.
  eauto 10.
Qed.

End StepLemmas.
End CoqLoad_f0295a06d6fb.
