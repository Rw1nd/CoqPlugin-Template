(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: mon_success_state_incr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a17fb9cc2119.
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
Lemma mon_success_state_incr:
  forall (A : Type) (m : mon A) s a s' inc,
    m s = RTLgen.OK a s' inc ->
    state_incr s s'.
Proof.
  intros. exact inc.
Qed.

End CoqLoad_a17fb9cc2119.
