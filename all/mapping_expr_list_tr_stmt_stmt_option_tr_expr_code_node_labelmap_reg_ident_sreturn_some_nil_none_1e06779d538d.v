(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_stmt_return_some_inv_strong
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1e06779d538d.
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
Lemma tr_stmt_return_some_inv_strong :
  forall c map a ns nd nexits ngoto nret rret,
    tr_stmt c map (Sreturn (Some a)) ns nd nexits ngoto nret (Some rret) ->
    tr_expr c map nil a ns nret rret None.
Proof.
  intros c map a ns nd nexits ngoto nret rret H.
  inversion H; subst; auto.
Qed.

End CoqLoad_1e06779d538d.
