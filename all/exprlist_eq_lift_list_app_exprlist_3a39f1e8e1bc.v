(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: lift_list_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3a39f1e8e1bc.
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

Lemma lift_exprlist_app :
  forall p al bl,
    lift_exprlist p (app_exprlist al bl) =
    app_exprlist (lift_exprlist p al) (lift_exprlist p bl).
Proof.
  induction al; simpl; intros.
  - reflexivity.
  - rewrite IHal.
    reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma lift_list_app :
  forall al bl,
    lift_list (app_exprlist al bl) =
    app_exprlist (lift_list al) (lift_list bl).
Proof.
  intros.
  unfold lift_list.
  apply lift_exprlist_app.
Qed.

End CoqLoad_3a39f1e8e1bc.
