(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_expr_Elet_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f3dcae9e1c3b.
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
Lemma tr_expr_Elet_inv :
  forall c map pr b1 b2 ns nd rd dst,
    tr_expr c map pr (Elet b1 b2) ns nd rd dst ->
    exists n1 r,
      ~ reg_in_map map r /\
      tr_expr c map pr b1 ns n1 r None /\
      tr_expr c (add_letvar map r) pr b2 n1 nd rd dst.
Proof.
  intros c map pr b1 b2 ns nd rd dst H.
  inversion H; subst.
  exists n1, r.
  repeat split; auto.
Qed.

End CoqLoad_f3dcae9e1c3b.
