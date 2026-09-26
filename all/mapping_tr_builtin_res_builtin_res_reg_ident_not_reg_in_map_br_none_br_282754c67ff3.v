(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_builtin_res_none_reg_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_282754c67ff3.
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
Lemma tr_builtin_res_none_reg_inv :
  forall map r,
    tr_builtin_res map BR_none (BR r) ->
    ~ reg_in_map map r.
Proof.
  intros map r H.
  inversion H; subst; auto.
Qed.

End CoqLoad_282754c67ff3.
