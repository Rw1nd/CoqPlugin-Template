(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: simplify_store_not_special
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bb31138b2c60.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma simplify_store_not_special :
  forall chunk,
    chunk <> Mbool ->
    chunk <> Mint8signed ->
    chunk <> Mint16signed ->
    simplify_store chunk = chunk.
Proof.
  intros chunk Hb H8 H16.
  destruct chunk; simpl; try reflexivity;
    exfalso;
    try (apply Hb; reflexivity);
    try (apply H8; reflexivity);
    try (apply H16; reflexivity).
Qed.

End CoqLoad_bb31138b2c60.
