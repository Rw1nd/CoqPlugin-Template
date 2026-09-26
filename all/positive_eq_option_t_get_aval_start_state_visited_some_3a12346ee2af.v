(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_defined_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3a12346ee2af.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_defined_inv :
  forall enode eval n v,
    ((start_state enode eval).(aval)) ! n = Some v ->
    (start_state enode eval).(visited) n.
Proof.
  intros enode eval n v H.
  destruct (peq n enode) as [Heq | Hneq].
  - subst; simpl; auto.
  - simpl in H.
    rewrite PTree.gso in H by auto.
    rewrite PTree.gempty in H.
    discriminate.
Qed.

End CoqLoad_3a12346ee2af.
