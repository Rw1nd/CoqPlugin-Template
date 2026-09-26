(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: return_reg_ok_some_not_fresh
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0ab67f394d93.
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

Lemma return_reg_ok_some_valid :
  forall s map r,
    return_reg_ok s map (Some r) ->
    reg_valid r s.
Proof.
  intros s map r H.
  inversion H; subst; auto.
Qed.

Lemma reg_valid_not_fresh :
  forall r s,
    reg_valid r s ->
    ~ reg_fresh r s.
Proof.
  intros r s Hvalid Hfresh.
  unfold reg_valid, reg_fresh in *.
  apply Hfresh.
  exact Hvalid.
Qed.


(* Extracted target lemma. *)
Lemma return_reg_ok_some_not_fresh :
  forall s map r,
    return_reg_ok s map (Some r) ->
    ~ reg_fresh r s.
Proof.
  intros s map r H.
  apply reg_valid_not_fresh.
  apply return_reg_ok_some_valid with (map := map).
  exact H.
Qed.

End CoqLoad_0ab67f394d93.
