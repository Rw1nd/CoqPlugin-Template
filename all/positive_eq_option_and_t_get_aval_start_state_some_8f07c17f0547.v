(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: start_state_only_defined
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8f07c17f0547.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma start_state_only_defined :
  forall enode eval n v,
    ((start_state enode eval).(aval)) ! n = Some v ->
    n = enode /\ v = eval.
Proof.
  intros enode eval n v H.
  destruct (peq n enode) as [Heq | Hneq].
  - subst.
    split; auto.
    simpl in H.
    rewrite PTree.gss in H.
    inversion H; auto.
  - simpl in H.
    rewrite PTree.gso in H by auto.
    rewrite PTree.gempty in H.
    discriminate.
Qed.

End CoqLoad_8f07c17f0547.
