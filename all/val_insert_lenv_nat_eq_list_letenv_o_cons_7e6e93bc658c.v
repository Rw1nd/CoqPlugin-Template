(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: insert_lenv_0_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7e6e93bc658c.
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
Lemma insert_lenv_0_inv :
  forall le v le',
    insert_lenv le O v le' ->
    le' = v :: le.
Proof.
  intros.
  inversion H; subst; reflexivity.
Qed.

End CoqLoad_7e6e93bc658c.
