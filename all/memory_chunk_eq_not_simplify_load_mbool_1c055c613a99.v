(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: simplify_load_not_Mbool
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1c055c613a99.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma simplify_load_not_Mbool :
  forall chunk,
    chunk <> Mbool ->
    simplify_load chunk = chunk.
Proof.
  intros chunk H.
  destruct chunk; simpl; try reflexivity.
  exfalso; apply H; reflexivity.
Qed.

End CoqLoad_1c055c613a99.
