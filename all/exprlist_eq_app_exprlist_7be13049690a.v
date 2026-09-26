(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: app_exprlist_assoc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7be13049690a.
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


(* Extracted target lemma. *)
Lemma app_exprlist_assoc :
  forall al bl cl,
    app_exprlist (app_exprlist al bl) cl =
    app_exprlist al (app_exprlist bl cl).
Proof.
  induction al; simpl; intros.
  - reflexivity.
  - rewrite IHal.
    reflexivity.
Qed.

End CoqLoad_7be13049690a.
