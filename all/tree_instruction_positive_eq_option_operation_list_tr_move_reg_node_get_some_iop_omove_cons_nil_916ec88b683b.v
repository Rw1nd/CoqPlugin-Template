(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_move_step
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_916ec88b683b.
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
Lemma tr_move_step :
  forall c ns rs nd rd,
    c ! ns = Some (Iop Omove (rs :: nil) rd nd) ->
    tr_move c ns rs nd rd.
Proof.
  intros.
  constructor.
  exact H.
Qed.

End CoqLoad_916ec88b683b.
