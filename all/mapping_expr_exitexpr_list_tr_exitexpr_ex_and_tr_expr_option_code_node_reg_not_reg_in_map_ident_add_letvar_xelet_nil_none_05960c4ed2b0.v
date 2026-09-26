(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_exitexpr_let_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_05960c4ed2b0.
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
Lemma tr_exitexpr_let_inv :
  forall c map a b ns nexits,
    tr_exitexpr c map (XElet a b) ns nexits ->
    exists r n1,
      ~ reg_in_map map r /\
      tr_expr c map nil a ns n1 r None /\
      tr_exitexpr c (add_letvar map r) b n1 nexits.
Proof.
  intros c map a b ns nexits H.
  inversion H; subst.
  exists r, n1.
  repeat split; auto.
Qed.

End CoqLoad_05960c4ed2b0.
