(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: length_exprlist_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2788345a81aa.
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
Lemma length_exprlist_app :
  forall al bl,
    length_exprlist (app_exprlist al bl) =
    Nat.add (length_exprlist al) (length_exprlist bl).
Proof.
  induction al; simpl; intros.
  - reflexivity.
  - rewrite IHal.
    reflexivity.
Qed.

End CoqLoad_2788345a81aa.
