(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: map_valid_letvar
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f1e49695e539.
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

Lemma reg_in_map_letvar :
  forall m n r,
    nth_error m.(map_letvars) n = Some r ->
    reg_in_map m r.
Proof.
  intros m n r H.
  unfold reg_in_map.
  right.
  eapply nth_error_In; eauto.
Qed.


(* Extracted target lemma. *)
Lemma map_valid_letvar :
  forall m s n r,
    map_valid m s ->
    nth_error m.(map_letvars) n = Some r ->
    reg_valid r s.
Proof.
  intros m s n r Hvalid Hget.
  apply Hvalid.
  apply reg_in_map_letvar with (n := n).
  exact Hget.
Qed.

End CoqLoad_f1e49695e539.
