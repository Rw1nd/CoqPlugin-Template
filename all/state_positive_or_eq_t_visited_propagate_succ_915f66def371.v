(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: propagate_succ_visited_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_915f66def371.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma propagate_succ_visited_cases :
  forall s out n p,
    (propagate_succ s out n).(visited) p ->
    p = n \/ s.(visited) p.
Proof.
  intros s out n p H.
  unfold propagate_succ in H.
  destruct ((s.(aval)) ! n) as [oldl|] eqn:Hget; simpl in *.
  - destruct (L.beq oldl (L.lub oldl out)); simpl in *.
    + auto.
    + tauto.
  - tauto.
Qed.

End CoqLoad_915f66def371.
