(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_worklist
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_59722311ac88.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_worklist :
  forall enode eval,
    (start_state enode eval).(worklist) = Kildall.NodeSetForward.add enode Kildall.NodeSetForward.empty.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_59722311ac88.
