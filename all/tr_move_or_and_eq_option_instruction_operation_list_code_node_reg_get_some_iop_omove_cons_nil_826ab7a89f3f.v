(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_move_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_826ab7a89f3f.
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
Lemma tr_move_inv :
  forall c ns rs nd rd,
    tr_move c ns rs nd rd ->
    (ns = nd /\ rs = rd) \/
    c ! ns = Some (Iop Omove (rs :: nil) rd nd).
Proof.
  intros c ns rs nd rd H.
  inversion H; subst.
  - left. split; reflexivity.
  - right. exact H0.
Qed.

End CoqLoad_826ab7a89f3f.
