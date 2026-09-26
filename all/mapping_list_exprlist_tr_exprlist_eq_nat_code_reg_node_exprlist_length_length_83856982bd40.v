(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_exprlist_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_83856982bd40.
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
Lemma tr_exprlist_length :
  forall c map pr al ns nd rl,
    tr_exprlist c map pr al ns nd rl ->
    exprlist_length al = List.length rl.
Proof.
  intros c map pr al ns nd rl H.
  induction H; simpl; auto.
Qed.

End CoqLoad_83856982bd40.
