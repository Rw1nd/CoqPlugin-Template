(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: instr_within_bounds_lload_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4b2aed023d1e.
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
Lemma instr_within_bounds_lload_user:
  forall b chunk addr args dst,
    instr_within_bounds b (Lload chunk addr args dst) <->
    mreg_within_bounds b dst.
Proof.
  reflexivity.
Qed.

End CoqLoad_4b2aed023d1e.
