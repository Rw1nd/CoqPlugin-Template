(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: abstr_value_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4ae1a0acdccc.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma abstr_value_some :
  forall n s v,
    (s.(aval)) ! n = Some v ->
    abstr_value n s = v.
Proof.
  intros.
  unfold abstr_value.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_4ae1a0acdccc.
