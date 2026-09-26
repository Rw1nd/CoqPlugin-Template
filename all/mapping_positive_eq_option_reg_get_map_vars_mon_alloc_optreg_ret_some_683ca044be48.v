(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: alloc_optreg_some_bound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_683ca044be48.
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

Lemma find_var_bound:
  forall map name r,
    PTree.get name (map_vars map) = Some r ->
    find_var map name = ret r.
Proof.
  intros.
  unfold find_var.
  rewrite H.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma alloc_optreg_some_bound:
  forall map id r,
    PTree.get id (map_vars map) = Some r ->
    alloc_optreg map (Some id) = ret r.
Proof.
  intros.
  unfold alloc_optreg.
  apply find_var_bound.
  exact H.
Qed.

End CoqLoad_683ca044be48.
