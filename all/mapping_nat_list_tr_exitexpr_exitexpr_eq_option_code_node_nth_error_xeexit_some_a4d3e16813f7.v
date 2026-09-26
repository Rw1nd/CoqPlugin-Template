(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_exitexpr_exit_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a4d3e16813f7.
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
Lemma tr_exitexpr_exit_inv :
  forall c map x ns nexits,
    tr_exitexpr c map (XEexit x) ns nexits ->
    nth_error nexits x = Some ns.
Proof.
  intros c map x ns nexits H.
  inversion H; subst; auto.
Qed.

End CoqLoad_a4d3e16813f7.
