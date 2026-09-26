(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: bind_ret_l
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6af5c1b20aff.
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
Lemma bind_ret_l:
  forall (A B : Type) (x : A) (g : A -> mon B),
    bind (ret x) g = g x.
Proof.
  intros.
  apply functional_extensionality_dep; intro s.
  unfold bind, ret.
  destruct (g x s) as [msg | b s' inc]; simpl.
  - reflexivity.
  - f_equal. apply proof_irrelevance.
Qed.

End CoqLoad_6af5c1b20aff.
