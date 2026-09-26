(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_condition_CEcondition_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_624854c407c3.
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
Lemma tr_condition_CEcondition_inv :
  forall c map pr a1 a2 a3 ns ntrue nfalse,
    tr_condition c map pr (CEcondition a1 a2 a3) ns ntrue nfalse ->
    exists n2 n3,
      tr_condition c map pr a1 ns n2 n3 /\
      tr_condition c map pr a2 n2 ntrue nfalse /\
      tr_condition c map pr a3 n3 ntrue nfalse.
Proof.
  intros c map pr a1 a2 a3 ns ntrue nfalse H.
  inversion H; subst.
  exists n2, n3.
  repeat split; auto.
Qed.

End CoqLoad_624854c407c3.
