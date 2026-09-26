(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_nodeset_visited_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cea38e46bd42.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_nodeset_visited_elim :
  forall enodes n,
    (start_state_nodeset enodes).(visited) n ->
    Kildall.NodeSetForward.In n enodes.
Proof.
  intros; simpl in *; auto.
Qed.

End CoqLoad_cea38e46bd42.
