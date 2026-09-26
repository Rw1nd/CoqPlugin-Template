(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: insert_lenv_functional
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_88d86e52ae39.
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
Lemma insert_lenv_functional :
  forall le p v le1,
    insert_lenv le p v le1 ->
    forall le2,
      insert_lenv le p v le2 ->
      le1 = le2.
Proof.
  intros le p v le1 H.
  induction H; intros le2 H2.
  - inversion H2; subst; reflexivity.
  - inversion H2; subst.
    f_equal.
    eauto.
Qed.

End CoqLoad_88d86e52ae39.
