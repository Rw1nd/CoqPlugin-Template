(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_visited_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_94663dee2654.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_visited_iff :
  forall enode eval n,
    (start_state enode eval).(visited) n <-> n = enode.
Proof.
  intros; split; simpl; auto.
Qed.

End CoqLoad_94663dee2654.
