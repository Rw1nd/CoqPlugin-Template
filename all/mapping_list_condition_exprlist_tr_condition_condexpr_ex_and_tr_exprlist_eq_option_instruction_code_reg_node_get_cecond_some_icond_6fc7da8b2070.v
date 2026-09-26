(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_condition_CEcond_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6fc7da8b2070.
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
Lemma tr_condition_CEcond_inv :
  forall c map pr cond bl ns ntrue nfalse,
    tr_condition c map pr (CEcond cond bl) ns ntrue nfalse ->
    exists n1 rl,
      tr_exprlist c map pr bl ns n1 rl /\
      c ! n1 = Some (Icond cond rl ntrue nfalse).
Proof.
  intros c map pr cond bl ns ntrue nfalse H.
  inversion H; subst.
  exists n1, rl.
  auto.
Qed.

End CoqLoad_6fc7da8b2070.
