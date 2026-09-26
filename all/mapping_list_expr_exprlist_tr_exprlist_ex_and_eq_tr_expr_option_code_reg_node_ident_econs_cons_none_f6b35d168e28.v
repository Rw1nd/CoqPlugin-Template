(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_exprlist_cons_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f6b35d168e28.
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
Lemma tr_exprlist_cons_inv :
  forall c map pr a al ns nd rlall,
    tr_exprlist c map pr (Econs a al) ns nd rlall ->
    exists r rl n1,
      rlall = r :: rl /\
      tr_expr c map pr a ns n1 r None /\
      tr_exprlist c map (r :: pr) al n1 nd rl.
Proof.
  intros c map pr a al ns nd rlall H.
  inversion H; subst.
  exists r1, rl, n1.
  repeat split; auto.
Qed.

End CoqLoad_f6b35d168e28.
