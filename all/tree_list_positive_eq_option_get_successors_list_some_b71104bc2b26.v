(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: successors_list_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b71104bc2b26.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma successors_list_some :
  forall successors pc l,
    successors ! pc = Some l ->
    successors_list successors pc = l.
Proof.
  intros.
  unfold successors_list.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_b71104bc2b26.
