(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_last_uses_get_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8e476e7ea95c.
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
Lemma derived_last_uses_get_some:
  forall f live pc i,
    analyze f = Some live ->
    ((f.(fn_code)) ! pc) = Some i ->
    ((last_uses f) ! pc) = Some (last_uses_at live pc i).
Proof.
  intros f live pc i Hlive Hcode.
  unfold last_uses.
  rewrite Hlive.
  rewrite PTree.gmap.
  rewrite Hcode.
  reflexivity.
Qed.

End CoqLoad_8e476e7ea95c.
