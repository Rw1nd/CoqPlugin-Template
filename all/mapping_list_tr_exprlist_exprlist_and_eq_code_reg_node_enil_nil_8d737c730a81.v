(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_exprlist_nil_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8d737c730a81.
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
Lemma tr_exprlist_nil_inv :
  forall c map pr ns nd rl,
    tr_exprlist c map pr Enil ns nd rl ->
    ns = nd /\ rl = nil.
Proof.
  intros c map pr ns nd rl H.
  inversion H; subst.
  auto.
Qed.

End CoqLoad_8d737c730a81.
