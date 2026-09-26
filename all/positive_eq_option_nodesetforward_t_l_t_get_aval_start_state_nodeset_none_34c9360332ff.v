(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_nodeset_aval_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_34c9360332ff.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_nodeset_aval_none :
  forall enodes n,
    ((start_state_nodeset enodes).(aval)) ! n = None.
Proof.
  intros; simpl; rewrite PTree.gempty; reflexivity.
Qed.

End CoqLoad_34c9360332ff.
