(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: reg_fresh_not_valid
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_86869c36180c.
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
Lemma reg_fresh_not_valid :
  forall r s,
    reg_fresh r s ->
    ~ reg_valid r s.
Proof.
  intros r s Hfresh Hvalid.
  unfold reg_valid, reg_fresh in *.
  apply Hfresh.
  exact Hvalid.
Qed.

End CoqLoad_86869c36180c.
