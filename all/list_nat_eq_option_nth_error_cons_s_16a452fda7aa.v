(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: nth_error_cons_S
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_16a452fda7aa.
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
Lemma nth_error_cons_S :
  forall (A : Type) (x : A) l n,
    nth_error (x :: l) (S n) = nth_error l n.
Proof.
  reflexivity.
Qed.

End CoqLoad_16a452fda7aa.
