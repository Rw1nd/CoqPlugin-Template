(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: mreg_within_bounds_non_callee_save_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1d3301ffb2fd.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Ordered.

From compcert Require Import Intv.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Machregs Locations.

From compcert Require Import Linear.

From compcert Require Import Conventions.

From compcert.backend Require Import Bounds.

Require Import Coq.Lists.List.

From Stdlib.Sorting Require Import SetoidList.

Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Local Open Scope list_scope.


(* Extracted target lemma. *)
Lemma mreg_within_bounds_non_callee_save_user:
  forall b r,
    is_callee_save r = false ->
    mreg_within_bounds b r.
Proof.
  intros b r Hfalse.
  unfold mreg_within_bounds.
  intros Htrue.
  rewrite Htrue in Hfalse.
  discriminate.
Qed.

End CoqLoad_1d3301ffb2fd.
