(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: insert_lenv_S_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_23b519b25857.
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
Lemma insert_lenv_S_inv :
  forall x le p w le',
    insert_lenv (x :: le) (S p) w le' ->
    exists le'',
      le' = x :: le'' /\ insert_lenv le p w le''.
Proof.
  intros.
  inversion H; subst.
  eauto.
Qed.

End CoqLoad_23b519b25857.
