(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_nodeset_defined_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3ab655bc9564.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_nodeset_defined_inv :
  forall enodes n v,
    ((start_state_nodeset enodes).(aval)) ! n = Some v ->
    (start_state_nodeset enodes).(visited) n.
Proof.
  intros.
  simpl in H.
  rewrite PTree.gempty in H.
  discriminate.
Qed.

End CoqLoad_3ab655bc9564.
