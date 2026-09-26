(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: target_reg_ok_other_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3cbb94576d63.
From compcert Require Import Coqlib.

From compcert Require Import Errors.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Switch.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import CminorSel.

From compcert Require Import RTL.

From compcert Require Import RTLgenspec.

From compcert Require Import RTLgen.

Fixpoint exprlist_length (el: exprlist) : nat :=
  match el with
  | Enil => O
  | Econs _ tl => S (exprlist_length tl)
  end.


(* Extracted target lemma. *)
Lemma target_reg_ok_other_intro :
  forall map pr a r,
    ~ reg_in_map map r ->
    ~ In r pr ->
    target_reg_ok map pr a r.
Proof.
  intros.
  constructor 3; auto.
Qed.

End CoqLoad_3cbb94576d63.
