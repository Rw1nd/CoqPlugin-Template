(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_stmt_assign_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7eddbd4454b1.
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
Lemma tr_stmt_assign_inv :
  forall c map id a ns nd nexits ngoto nret rret,
    tr_stmt c map (Sassign id a) ns nd nexits ngoto nret rret ->
    exists r,
      map.(map_vars) ! id = Some r /\
      tr_expr c map nil a ns nd r (Some id).
Proof.
  intros c map id a ns nd nexits ngoto nret rret H.
  inversion H; subst.
  exists r.
  auto.
Qed.

End CoqLoad_7eddbd4454b1.
