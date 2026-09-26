(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_abstr_value_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5e8bd46a00fa.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_abstr_value_neq :
  forall enode eval n,
    n <> enode ->
    abstr_value n (start_state enode eval) = L.bot.
Proof.
  intros.
  unfold abstr_value.
  simpl.
  rewrite PTree.gso by auto.
  rewrite PTree.gempty.
  reflexivity.
Qed.

End CoqLoad_5e8bd46a00fa.
