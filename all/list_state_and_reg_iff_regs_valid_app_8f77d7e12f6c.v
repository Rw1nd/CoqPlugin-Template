(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: regs_valid_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8f77d7e12f6c.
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
Lemma regs_valid_app :
  forall rl1 rl2 s,
    regs_valid (rl1 ++ rl2) s <-> regs_valid rl1 s /\ regs_valid rl2 s.
Proof.
  intros rl1 rl2 s.
  unfold regs_valid.
  split.
  - intros H.
    split.
    + intros r Hin.
      apply H.
      apply in_or_app.
      left.
      exact Hin.
    + intros r Hin.
      apply H.
      apply in_or_app.
      right.
      exact Hin.
  - intros [H1 H2] r Hin.
    apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    + apply H1. exact Hin.
    + apply H2. exact Hin.
Qed.

End CoqLoad_8f77d7e12f6c.
