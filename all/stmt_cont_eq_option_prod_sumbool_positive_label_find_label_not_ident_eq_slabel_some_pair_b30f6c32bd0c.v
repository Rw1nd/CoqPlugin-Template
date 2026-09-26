(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: find_label_Slabel
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b30f6c32bd0c.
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
Lemma find_label_Slabel :
  forall lbl lbl' s k,
    find_label lbl (Slabel lbl' s) k =
    if ident_eq lbl lbl' then Some (s, k) else find_label lbl s k.
Proof.
  reflexivity.
Qed.

End CoqLoad_b30f6c32bd0c.
