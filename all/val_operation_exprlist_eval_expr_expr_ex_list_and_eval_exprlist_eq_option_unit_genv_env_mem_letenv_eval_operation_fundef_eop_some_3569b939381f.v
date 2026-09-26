(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: eval_expr_Eop_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3569b939381f.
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


(* Extracted target lemma. *)
Lemma eval_expr_Eop_inv :
  forall le op al v,
    eval_expr ge sp e m le (Eop op al) v ->
    exists vl,
      eval_exprlist ge sp e m le al vl /\
      eval_operation ge sp op vl m = Some v.
Proof.
  intros.
  inversion H; subst.
  eauto.
Qed.

End EvalLemmas.
End CoqLoad_3569b939381f.
