(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: regs_valid_head
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c9e795269cb1.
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
Lemma regs_valid_head :
  forall r rl s,
    regs_valid (r :: rl) s ->
    reg_valid r s.
Proof.
  unfold regs_valid.
  intros r rl s H.
  apply H.
  left.
  reflexivity.
Qed.

End CoqLoad_c9e795269cb1.
