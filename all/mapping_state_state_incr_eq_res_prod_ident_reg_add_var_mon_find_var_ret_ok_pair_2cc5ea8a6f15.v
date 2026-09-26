(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: add_var_find_var_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2cc5ea8a6f15.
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


(* Extracted target lemma. *)
Lemma add_var_find_var_same:
  forall map name s r map' s' inc,
    add_var map name s = RTLgen.OK (r, map') s' inc ->
    find_var map' name = ret r.
Proof.
  intros.
  unfold add_var, bind, new_reg, ret in H.
  simpl in H.
  inversion H; subst.
  unfold find_var.
  simpl.
  rewrite PTree.gss.
  reflexivity.
Qed.

End CoqLoad_2cc5ea8a6f15.
