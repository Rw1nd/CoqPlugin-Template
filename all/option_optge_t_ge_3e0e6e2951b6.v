(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: optge_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3e0e6e2951b6.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma optge_refl :
  (forall x, L.ge x x) ->
  forall ol, optge ol ol.
Proof.
  intros Hrefl [l|].
  - constructor; auto.
  - constructor.
Qed.

End CoqLoad_3e0e6e2951b6.
