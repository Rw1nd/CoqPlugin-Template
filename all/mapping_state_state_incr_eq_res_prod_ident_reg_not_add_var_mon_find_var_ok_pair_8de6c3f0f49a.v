(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: add_var_find_var_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8de6c3f0f49a.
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
Lemma add_var_find_var_other:
  forall map x y s r map' s' inc,
    y <> x ->
    add_var map x s = RTLgen.OK (r, map') s' inc ->
    find_var map' y = find_var map y.
Proof.
  intros.
  unfold add_var, bind, new_reg, ret in H0.
  simpl in H0.
  inversion H0; subst.
  unfold find_var.
  simpl.
  rewrite PTree.gso by auto.
  reflexivity.
Qed.

End CoqLoad_8de6c3f0f49a.
