(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: alloc_label_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_77d9eeea0b5a.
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
Lemma alloc_label_eq:
  forall lbl map,
    alloc_label lbl map =
    bind reserve_instr (fun n => ret (PTree.set lbl n map)).
Proof.
  reflexivity.
Qed.

End CoqLoad_77d9eeea0b5a.
