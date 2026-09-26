(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: reserve_labels_label
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7d0e6313d0fb.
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
Lemma reserve_labels_label:
  forall lbl s1 lm,
    reserve_labels (Slabel lbl s1) lm =
    bind (reserve_labels s1 lm) (fun lm' => alloc_label lbl lm').
Proof.
  reflexivity.
Qed.

End CoqLoad_7d0e6313d0fb.
