(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: convert_builtin_args_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_85e1e4c24318.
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
Lemma convert_builtin_args_length:
  forall (A : Type) (al : list (builtin_arg expr)) (rl : list A),
    List.length (convert_builtin_args al rl) = List.length al.
Proof.
  intros A al.
  induction al as [|a al IH]; intros rl; simpl.
  - reflexivity.
  - destruct (convert_builtin_arg a rl) as [a' rl1].
    simpl. rewrite IH. reflexivity.
Qed.

End CoqLoad_85e1e4c24318.
