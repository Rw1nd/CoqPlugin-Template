(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: alloc_reg_builtin
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bda52b4d74fe.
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
Lemma alloc_reg_builtin:
  forall map ef al,
    alloc_reg map (Ebuiltin ef al) = new_reg.
Proof.
  reflexivity.
Qed.

End CoqLoad_bda52b4d74fe.
