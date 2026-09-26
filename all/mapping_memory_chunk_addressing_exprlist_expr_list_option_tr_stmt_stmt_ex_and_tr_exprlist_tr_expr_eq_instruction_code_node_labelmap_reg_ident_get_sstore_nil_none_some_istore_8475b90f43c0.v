(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_stmt_store_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8475b90f43c0.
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
Lemma tr_stmt_store_inv :
  forall c map chunk addr al b ns nd nexits ngoto nret rret,
    tr_stmt c map (Sstore chunk addr al b) ns nd nexits ngoto nret rret ->
    exists rd n1 rl n2,
      tr_exprlist c map nil al ns n1 rl /\
      tr_expr c map rl b n1 n2 rd None /\
      c ! n2 = Some (Istore chunk addr rl rd nd).
Proof.
  intros c map chunk addr al b ns nd nexits ngoto nret rret H.
  inversion H; subst.
  exists rd, n1, rl, n2.
  repeat split; auto.
Qed.

End CoqLoad_8475b90f43c0.
