(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: reg_in_map_letvar
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f5c94e3a17ab.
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

End CoqLoad_f5c94e3a17ab.
