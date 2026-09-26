(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: app_exprlist_Enil_l
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6f87e64c193b.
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
Lemma app_exprlist_Enil_l :
  forall al, app_exprlist Enil al = al.
Proof.
  reflexivity.
Qed.

End CoqLoad_6f87e64c193b.
