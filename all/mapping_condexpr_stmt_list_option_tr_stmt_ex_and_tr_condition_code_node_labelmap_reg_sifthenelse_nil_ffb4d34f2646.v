(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_stmt_ifthenelse_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ffb4d34f2646.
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
Lemma tr_stmt_ifthenelse_inv :
  forall c map a strue sfalse ns nd nexits ngoto nret rret,
    tr_stmt c map (Sifthenelse a strue sfalse) ns nd nexits ngoto nret rret ->
    exists ntrue nfalse,
      tr_stmt c map strue ntrue nd nexits ngoto nret rret /\
      tr_stmt c map sfalse nfalse nd nexits ngoto nret rret /\
      tr_condition c map nil a ns ntrue nfalse.
Proof.
  intros c map a strue sfalse ns nd nexits ngoto nret rret H.
  inversion H; subst.
  exists ntrue, nfalse.
  repeat split; auto.
Qed.

End CoqLoad_ffb4d34f2646.
