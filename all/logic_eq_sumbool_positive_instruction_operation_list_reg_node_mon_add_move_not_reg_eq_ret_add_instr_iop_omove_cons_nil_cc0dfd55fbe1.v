(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: add_move_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cc0dfd55fbe1.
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
Lemma add_move_eq:
  forall rs rd nd,
    add_move rs rd nd =
    if Reg.eq rs rd
    then ret nd
    else add_instr (Iop Omove (rs :: nil) rd nd).
Proof.
  reflexivity.
Qed.

End CoqLoad_cc0dfd55fbe1.
