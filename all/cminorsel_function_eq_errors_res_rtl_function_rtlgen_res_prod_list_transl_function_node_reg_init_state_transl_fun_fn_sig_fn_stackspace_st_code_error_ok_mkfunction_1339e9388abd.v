(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: transl_function_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1339e9388abd.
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
Lemma transl_function_eq:
  forall f,
    transl_function f =
    match transl_fun f init_state with
    | RTLgen.Error msg => Errors.Error msg
    | RTLgen.OK (nentry, rparams) s inc =>
        Errors.OK
          (RTL.mkfunction f.(CminorSel.fn_sig) rparams
             f.(CminorSel.fn_stackspace) s.(st_code) nentry)
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_1339e9388abd.
