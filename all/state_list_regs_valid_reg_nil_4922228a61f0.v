(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: regs_valid_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4922228a61f0.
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
Lemma regs_valid_nil :
  forall s,
    regs_valid nil s.
Proof.
  unfold regs_valid.
  intros s r H.
  inversion H.
Qed.

End CoqLoad_4922228a61f0.
