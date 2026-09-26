(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_nodeset_abstr_value
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e346bf38949a.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_nodeset_abstr_value :
  forall enodes n,
    abstr_value n (start_state_nodeset enodes) = L.bot.
Proof.
  intros.
  unfold abstr_value.
  simpl.
  reflexivity.
Qed.

End CoqLoad_e346bf38949a.
