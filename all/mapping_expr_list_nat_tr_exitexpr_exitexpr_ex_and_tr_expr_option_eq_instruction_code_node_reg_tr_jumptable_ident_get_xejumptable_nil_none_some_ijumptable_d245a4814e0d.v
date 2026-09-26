(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_exitexpr_jumptable_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d245a4814e0d.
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
Lemma tr_exitexpr_jumptable_inv :
  forall c map a tbl ns nexits,
    tr_exitexpr c map (XEjumptable a tbl) ns nexits ->
    exists n1 r tbl',
      tr_jumptable nexits tbl tbl' /\
      tr_expr c map nil a ns n1 r None /\
      c ! n1 = Some (Ijumptable r tbl').
Proof.
  intros c map a tbl ns nexits H.
  inversion H; subst.
  exists n1, r, tbl'.
  repeat split; auto.
Qed.

End CoqLoad_d245a4814e0d.
