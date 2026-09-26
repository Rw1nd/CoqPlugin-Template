(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: convert_builtin_args_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_62ca04db669c.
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
Lemma convert_builtin_args_cons:
  forall (A : Type) (a : builtin_arg expr) al (rl : list A),
    convert_builtin_args (a :: al) rl =
    let (a', rl1) := convert_builtin_arg a rl in
    a' :: convert_builtin_args al rl1.
Proof.
  reflexivity.
Qed.

End CoqLoad_62ca04db669c.
