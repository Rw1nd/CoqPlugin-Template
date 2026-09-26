(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_stmt_tailcall_ind_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a744ce181652.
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
Lemma tr_stmt_tailcall_ind_inv :
  forall c map sig b cl ns nd nexits ngoto nret rret,
    tr_stmt c map (Stailcall sig (@inl CminorSel.expr ident b) cl)
            ns nd nexits ngoto nret rret ->
    exists n1 rf n2 rargs,
      tr_expr c map nil b ns n1 rf None /\
      tr_exprlist c map (rf :: nil) cl n1 n2 rargs /\
      c ! n2 = Some (Itailcall sig (@inl reg ident rf) rargs).
Proof.
  intros c map sig b cl ns nd nexits ngoto nret rret H.
  inversion H; subst.
  exists n1, rf, n2, rargs.
  repeat split; auto.
Qed.

End CoqLoad_a744ce181652.
