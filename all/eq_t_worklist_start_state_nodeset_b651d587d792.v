(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_nodeset_worklist
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b651d587d792.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_nodeset_worklist :
  forall enodes,
    (start_state_nodeset enodes).(worklist) = enodes.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_b651d587d792.
