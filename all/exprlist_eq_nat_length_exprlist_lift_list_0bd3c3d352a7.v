(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: length_exprlist_lift_list
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0bd3c3d352a7.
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

Lemma length_exprlist_lift_exprlist :
  forall p al,
    length_exprlist (lift_exprlist p al) = length_exprlist al.
Proof.
  induction al; simpl; intros.
  - reflexivity.
  - rewrite IHal.
    reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma length_exprlist_lift_list :
  forall al,
    length_exprlist (lift_list al) = length_exprlist al.
Proof.
  intros.
  unfold lift_list.
  apply length_exprlist_lift_exprlist.
Qed.

End CoqLoad_0bd3c3d352a7.
