(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_jumptable_lookup_nth
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d7306541c1cf.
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

Lemma tr_jumptable_inv :
  forall nexits tbl ttbl v act,
    tr_jumptable nexits tbl ttbl ->
    list_nth_z tbl v = Some act ->
    exists n, list_nth_z ttbl v = Some n /\ nth_error nexits act = Some n.
Proof.
  intros nexits tbl ttbl v act Htbl Hnth.
  unfold tr_jumptable in Htbl.
  apply Htbl.
  exact Hnth.
Qed.


(* Extracted target lemma. *)
Lemma tr_jumptable_lookup_nth :
  forall nexits tbl ttbl v act n,
    tr_jumptable nexits tbl ttbl ->
    list_nth_z tbl v = Some act ->
    list_nth_z ttbl v = Some n ->
    nth_error nexits act = Some n.
Proof.
  intros nexits tbl ttbl v act n Htbl Hsrc Htgt.
  destruct (tr_jumptable_inv _ _ _ _ _ Htbl Hsrc) as [n' [H1 H2]].
  rewrite Htgt in H1.
  inversion H1; subst.
  exact H2.
Qed.

End CoqLoad_d7306541c1cf.
