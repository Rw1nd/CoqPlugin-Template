(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: transl_stmt_Sseq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0538a78325df.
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
Lemma transl_stmt_Sseq:
  forall map s1 s2 nd nexits ngoto nret rret,
    transl_stmt map (Sseq s1 s2) nd nexits ngoto nret rret =
    bind (transl_stmt map s2 nd nexits ngoto nret rret)
         (fun ns => transl_stmt map s1 ns nexits ngoto nret rret).
Proof.
  reflexivity.
Qed.

End CoqLoad_0538a78325df.
