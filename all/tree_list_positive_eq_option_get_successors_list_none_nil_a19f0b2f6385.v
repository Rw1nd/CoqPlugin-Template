(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: successors_list_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a19f0b2f6385.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma successors_list_none :
  forall successors pc,
    successors ! pc = None ->
    successors_list successors pc = nil.
Proof.
  intros.
  unfold successors_list.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_a19f0b2f6385.
