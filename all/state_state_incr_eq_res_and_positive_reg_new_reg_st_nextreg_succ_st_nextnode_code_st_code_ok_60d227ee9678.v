(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: new_reg_ok
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_60d227ee9678.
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
Lemma new_reg_ok:
  forall s r s' inc,
    new_reg s = RTLgen.OK r s' inc ->
    r = st_nextreg s /\
    st_nextreg s' = Pos.succ (st_nextreg s) /\
    st_nextnode s' = st_nextnode s /\
    st_code s' = st_code s.
Proof.
  intros.
  unfold new_reg in H.
  inversion H; subst.
  repeat split; reflexivity.
Qed.

End CoqLoad_60d227ee9678.
