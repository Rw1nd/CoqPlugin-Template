(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: eval_exprlist_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_565826d7d98d.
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
Lemma eval_exprlist_app :
  forall le al vl,
    eval_exprlist ge sp e m le al vl ->
    forall bl wl,
      eval_exprlist ge sp e m le bl wl ->
      eval_exprlist ge sp e m le (app_exprlist al bl) (vl ++ wl).
Proof.
  intros le al vl H.
  induction H; intros bl wl Hbl; simpl.
  - exact Hbl.
  - constructor; auto.
Qed.

End EvalLemmas.
End CoqLoad_565826d7d98d.
