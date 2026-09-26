(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_exitexpr_exit_succ
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_12ed64323b2b.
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
Lemma tr_exitexpr_exit_succ :
  forall c map n ns n0 nexits,
    nth_error nexits n = Some ns ->
    tr_exitexpr c map (XEexit (S n)) ns (n0 :: nexits).
Proof.
  intros.
  apply tr_XEcond.
  simpl.
  exact H.
Qed.

End CoqLoad_12ed64323b2b.
