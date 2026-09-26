(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: offset_local_succ
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1152dbaabed4.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma offset_local_succ :
  forall fe x,
    offset_local fe (x + 1) = offset_local fe x + 4.
Proof.
  intros.
  unfold offset_local.
  lia.
Qed.

End CoqLoad_1152dbaabed4.
