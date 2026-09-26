(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: step_call_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_613db15f3ec8.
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
Lemma step_call_inv :
  forall f optid sig a bl k sp e m t st',
    step ge (State f (Scall optid sig a bl) k sp e m) t st' ->
    exists vf, exists vargs, exists fd,
      eval_expr_or_symbol ge sp e m nil a vf /\
      eval_exprlist ge sp e m nil bl vargs /\
      Genv.find_funct ge vf = Some fd /\
      funsig fd = sig /\
      t = E0 /\
      st' = Callstate fd vargs (Kcall optid f sp e k) m.
Proof.
  intros.
  inversion H; subst.
  eauto 12.
Qed.

End StepLemmas.
End CoqLoad_613db15f3ec8.
