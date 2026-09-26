(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: mreg_within_bounds_in_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7ab70b883453.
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
Lemma mreg_within_bounds_in_user:
  forall b r,
    In r (used_callee_save b) ->
    mreg_within_bounds b r.
Proof.
  intros b r Hin.
  unfold mreg_within_bounds.
  intros _.
  exact Hin.
Qed.

End CoqLoad_7ab70b883453.
