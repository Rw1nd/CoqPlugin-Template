(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_visited_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2236cd91d49a.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_visited_elim :
  forall enode eval n,
    (start_state enode eval).(visited) n ->
    n = enode.
Proof.
  intros; simpl in *; auto.
Qed.

End CoqLoad_2236cd91d49a.
