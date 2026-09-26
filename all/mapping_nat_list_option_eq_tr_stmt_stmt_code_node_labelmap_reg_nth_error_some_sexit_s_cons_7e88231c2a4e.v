(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_stmt_exit_succ
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7e88231c2a4e.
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
Lemma tr_stmt_exit_succ :
  forall c map n ns nd n0 nexits ngoto nret rret,
    nth_error nexits n = Some ns ->
    tr_stmt c map (Sexit (S n)) ns nd (n0 :: nexits) ngoto nret rret.
Proof.
  intros.
  apply tr_Sexit.
  simpl.
  exact H.
Qed.

End CoqLoad_7e88231c2a4e.
