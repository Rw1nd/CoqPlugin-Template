(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_last_uses_get_some_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_098bba9811c5.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import RTL.

From compcert Require Import Kildall.

From compcert Require Import Liveness.


(* Extracted target lemma. *)
Lemma derived_last_uses_get_some_none:
  forall f live pc,
    analyze f = Some live ->
    ((f.(fn_code)) ! pc) = None ->
    ((last_uses f) ! pc) = None.
Proof.
  intros f live pc Hlive Hcode.
  unfold last_uses.
  rewrite Hlive.
  rewrite PTree.gmap.
  rewrite Hcode.
  reflexivity.
Qed.

End CoqLoad_098bba9811c5.
