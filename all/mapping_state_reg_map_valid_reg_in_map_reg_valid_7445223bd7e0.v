(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: map_valid_reg_in_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7445223bd7e0.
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
Lemma map_valid_reg_in_map :
  forall m s r,
    map_valid m s ->
    reg_in_map m r ->
    reg_valid r s.
Proof.
  intros m s r Hvalid Hin.
  apply Hvalid.
  exact Hin.
Qed.

End CoqLoad_7445223bd7e0.
