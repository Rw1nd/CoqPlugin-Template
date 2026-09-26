(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_stmt_seq_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_67e1e29be338.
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
Lemma tr_stmt_seq_inv :
  forall c map s1 s2 ns nd nexits ngoto nret rret,
    tr_stmt c map (Sseq s1 s2) ns nd nexits ngoto nret rret ->
    exists n,
      tr_stmt c map s2 n nd nexits ngoto nret rret /\
      tr_stmt c map s1 ns n nexits ngoto nret rret.
Proof.
  intros c map s1 s2 ns nd nexits ngoto nret rret H.
  inversion H; subst.
  exists n.
  auto.
Qed.

End CoqLoad_67e1e29be338.
