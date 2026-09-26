(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_condition_CElet_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f299aaf97efa.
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
Lemma tr_condition_CElet_inv :
  forall c map pr a b ns ntrue nfalse,
    tr_condition c map pr (CElet a b) ns ntrue nfalse ->
    exists r n1,
      ~ reg_in_map map r /\
      tr_expr c map pr a ns n1 r None /\
      tr_condition c (add_letvar map r) pr b n1 ntrue nfalse.
Proof.
  intros c map pr a b ns ntrue nfalse H.
  inversion H; subst.
  exists r, n1.
  repeat split; auto.
Qed.

End CoqLoad_f299aaf97efa.
