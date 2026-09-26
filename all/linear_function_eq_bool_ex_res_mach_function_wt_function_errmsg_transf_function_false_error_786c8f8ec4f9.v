(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transf_function_illformed_error
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_786c8f8ec4f9.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transf_function_illformed_error :
  forall f,
    wt_function f = false ->
    exists msg, transf_function f = Error msg.
Proof.
  intros f Hwt.
  unfold transf_function.
  rewrite Hwt.
  simpl.
  eexists.
  reflexivity.
Qed.

End CoqLoad_786c8f8ec4f9.
