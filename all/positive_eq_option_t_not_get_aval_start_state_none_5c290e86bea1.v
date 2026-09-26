(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_aval_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5c290e86bea1.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_aval_neq :
  forall enode eval n,
    n <> enode ->
    ((start_state enode eval).(aval)) ! n = None.
Proof.
  intros.
  simpl.
  rewrite PTree.gso by auto.
  rewrite PTree.gempty.
  reflexivity.
Qed.

End CoqLoad_5c290e86bea1.
