(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: optge_none_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2500f501c9a0.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma optge_none_right :
  forall ol,
    optge ol None.
Proof.
  intros; constructor.
Qed.

End CoqLoad_2500f501c9a0.
