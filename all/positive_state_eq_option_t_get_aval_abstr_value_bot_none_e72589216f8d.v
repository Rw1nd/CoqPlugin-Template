(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: abstr_value_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e72589216f8d.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma abstr_value_none :
  forall n s,
    (s.(aval)) ! n = None ->
    abstr_value n s = L.bot.
Proof.
  intros.
  unfold abstr_value.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_e72589216f8d.
