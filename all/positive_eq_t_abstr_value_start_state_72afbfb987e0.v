(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_abstr_value_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_72afbfb987e0.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_abstr_value_eq :
  forall enode eval,
    abstr_value enode (start_state enode eval) = eval.
Proof.
  intros.
  unfold abstr_value.
  simpl.
  rewrite PTree.gss.
  reflexivity.
Qed.

End CoqLoad_72afbfb987e0.
