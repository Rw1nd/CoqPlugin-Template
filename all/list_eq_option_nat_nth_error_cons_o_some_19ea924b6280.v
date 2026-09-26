(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: nth_error_cons_0
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_19ea924b6280.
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
Lemma nth_error_cons_0 :
  forall (A : Type) (x : A) l,
    nth_error (x :: l) 0 = Some x.
Proof.
  reflexivity.
Qed.

End CoqLoad_19ea924b6280.
