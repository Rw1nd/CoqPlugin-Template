(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: insert_lenv_nth_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_34050a165713.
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
Lemma insert_lenv_nth_same :
  forall le p v le',
    insert_lenv le p v le' ->
    nth_error le' p = Some v.
Proof.
  intros le p v le' H.
  induction H; simpl; auto.
Qed.

End CoqLoad_34050a165713.
