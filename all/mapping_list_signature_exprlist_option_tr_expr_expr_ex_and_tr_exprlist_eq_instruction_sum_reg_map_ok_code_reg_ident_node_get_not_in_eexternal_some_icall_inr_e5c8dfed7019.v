(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_expr_Eexternal_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e5c8dfed7019.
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
Lemma tr_expr_Eexternal_inv :
  forall c map pr id sg al ns nd rd dst,
    tr_expr c map pr (Eexternal id sg al) ns nd rd dst ->
    exists n1 rl,
      tr_exprlist c map pr al ns n1 rl /\
      c ! n1 = Some (Icall sg (@inr reg ident id) rl rd nd) /\
      reg_map_ok map rd dst /\
      ~ In rd pr.
Proof.
  intros c map pr id sg al ns nd rd dst H.
  inversion H; subst.
  exists n1, rl.
  repeat split; auto.
Qed.

End CoqLoad_e5c8dfed7019.
