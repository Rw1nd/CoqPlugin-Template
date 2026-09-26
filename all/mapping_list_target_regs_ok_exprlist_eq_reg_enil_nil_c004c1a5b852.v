(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: target_regs_ok_nil_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c004c1a5b852.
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
Lemma target_regs_ok_nil_inv :
  forall map pr rl,
    target_regs_ok map pr Enil rl ->
    rl = nil.
Proof.
  intros map pr rl H.
  inversion H; subst; auto.
Qed.

End CoqLoad_c004c1a5b852.
