(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: alloc_reg_letvar_bound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_46183786d250.
From compcert Require Import Coqlib.

From compcert Require Errors.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Switch.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import CminorSel.

From compcert Require Import RTL.

From compcert Require Import RTLgen.

Require Import List.

Require Import String.

Require Import FunctionalExtensionality.

Require Import ProofIrrelevance.

Import ListNotations.

Local Open Scope string_scope.

Fixpoint exprlist_length (al : exprlist) : nat :=
  match al with
  | Enil => 0
  | Econs _ tl => S (exprlist_length tl)
  end.

Lemma find_letvar_bound:
  forall map idx r,
    nth_error (map_letvars map) idx = Some r ->
    find_letvar map idx = ret r.
Proof.
  intros.
  unfold find_letvar.
  rewrite H.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma alloc_reg_letvar_bound:
  forall map n r,
    nth_error (map_letvars map) n = Some r ->
    alloc_reg map (Eletvar n) = ret r.
Proof.
  intros.
  unfold alloc_reg.
  apply find_letvar_bound.
  exact H.
Qed.

End CoqLoad_46183786d250.
