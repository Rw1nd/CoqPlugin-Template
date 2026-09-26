(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: reserve_instr_ok
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cc6065830c9a.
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
Lemma reserve_instr_ok:
  forall s n s' inc,
    reserve_instr s = RTLgen.OK n s' inc ->
    n = st_nextnode s /\
    st_nextreg s' = st_nextreg s /\
    st_nextnode s' = Pos.succ (st_nextnode s) /\
    st_code s' = st_code s.
Proof.
  intros.
  unfold reserve_instr in H.
  inversion H; subst.
  repeat split; reflexivity.
Qed.

End CoqLoad_cc6065830c9a.
