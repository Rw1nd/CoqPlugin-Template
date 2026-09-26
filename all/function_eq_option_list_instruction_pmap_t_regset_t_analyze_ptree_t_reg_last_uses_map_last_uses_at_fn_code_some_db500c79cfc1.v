(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_last_uses_analyze_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_db500c79cfc1.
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
Lemma derived_last_uses_analyze_some:
  forall f live,
    analyze f = Some live ->
    last_uses f = PTree.map (last_uses_at live) (f.(fn_code)).
Proof.
  intros f live H.
  unfold last_uses.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_db500c79cfc1.
