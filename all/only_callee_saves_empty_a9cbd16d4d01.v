(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: only_callee_saves_empty_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a9cbd16d4d01.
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
Lemma only_callee_saves_empty_user:
  only_callee_saves RegSet.empty.
Proof.
  unfold only_callee_saves.
  intros r HIn.
  exfalso.
  exact (RegSet.empty_1 HIn).
Qed.

End CoqLoad_a9cbd16d4d01.
