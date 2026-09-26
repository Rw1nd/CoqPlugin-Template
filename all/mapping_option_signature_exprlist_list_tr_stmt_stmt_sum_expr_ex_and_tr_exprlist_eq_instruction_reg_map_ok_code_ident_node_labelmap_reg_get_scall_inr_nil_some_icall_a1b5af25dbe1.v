(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_stmt_call_imm_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a1b5af25dbe1.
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
Lemma tr_stmt_call_imm_inv :
  forall c map optid sig id cl ns nd nexits ngoto nret rret,
    tr_stmt c map (Scall optid sig (@inr CminorSel.expr ident id) cl)
            ns nd nexits ngoto nret rret ->
    exists rd n2 rargs,
      tr_exprlist c map nil cl ns n2 rargs /\
      c ! n2 = Some (Icall sig (@inr reg ident id) rargs rd nd) /\
      reg_map_ok map rd optid.
Proof.
  intros c map optid sig id cl ns nd nexits ngoto nret rret H.
  inversion H; subst.
  exists rd, n2, rargs.
  repeat split; auto.
Qed.

End CoqLoad_a1b5af25dbe1.
