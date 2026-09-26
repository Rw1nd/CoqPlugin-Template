(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: set_builtin_res_BR_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ec5efa2a2a01.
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
Lemma set_builtin_res_BR_same :
  forall id v e,
    PTree.get id (set_builtin_res (BR id) v e) = Some v.
Proof.
  intros.
  unfold set_builtin_res.
  rewrite PTree.gss.
  reflexivity.
Qed.

End CoqLoad_ec5efa2a2a01.
