(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: app_exprlist_Enil_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_af834390b724.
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
Lemma app_exprlist_Enil_r :
  forall al, app_exprlist al Enil = al.
Proof.
  induction al; simpl; auto.
  rewrite IHal.
  reflexivity.
Qed.

End CoqLoad_af834390b724.
