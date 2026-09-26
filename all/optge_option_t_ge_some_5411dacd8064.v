(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: optge_some_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5411dacd8064.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma optge_some_intro :
  forall l l',
    L.ge l l' ->
    optge (Some l) (Some l').
Proof.
  intros; constructor; auto.
Qed.

End CoqLoad_5411dacd8064.
