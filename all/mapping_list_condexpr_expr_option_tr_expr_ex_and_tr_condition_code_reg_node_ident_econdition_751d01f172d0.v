(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_expr_Econdition_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_751d01f172d0.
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
Lemma tr_expr_Econdition_inv :
  forall c map pr a ifso ifnot ns nd rd dst,
    tr_expr c map pr (Econdition a ifso ifnot) ns nd rd dst ->
    exists ntrue nfalse,
      tr_condition c map pr a ns ntrue nfalse /\
      tr_expr c map pr ifso ntrue nd rd dst /\
      tr_expr c map pr ifnot nfalse nd rd dst.
Proof.
  intros c map pr a ifso ifnot ns nd rd dst H.
  inversion H; subst.
  exists ntrue, nfalse.
  repeat split; auto.
Qed.

End CoqLoad_751d01f172d0.
