(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: set_builtin_res_BR_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4318a7d8cd1d.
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
Lemma set_builtin_res_BR_other :
  forall id id' v e,
    id' <> id ->
    PTree.get id' (set_builtin_res (BR id) v e) = PTree.get id' e.
Proof.
  intros.
  unfold set_builtin_res.
  rewrite PTree.gso; auto.
Qed.

End CoqLoad_4318a7d8cd1d.
