(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_expr_Eletvar_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9714b4a0b56a.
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
Lemma tr_expr_Eletvar_inv :
  forall c map pr n ns nd rd dst,
    tr_expr c map pr (Eletvar n) ns nd rd dst ->
    exists r,
      nth_error map.(map_letvars) n = Some r /\
      (((rd = r /\ dst = None) \/ (reg_map_ok map rd dst /\ ~ In rd pr))) /\
      tr_move c ns r nd rd.
Proof.
  intros c map pr n ns nd rd dst H.
  inversion H; subst.
  exists r.
  repeat split; auto.
Qed.

End CoqLoad_9714b4a0b56a.
