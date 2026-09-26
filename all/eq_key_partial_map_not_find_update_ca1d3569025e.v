(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_find_update_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ca1d3569025e.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From VFA Require Import Perm.

From VFA Require Import Maps.

From VFA Require Import Sort.

From VFA Require Import SearchTree.

From Stdlib Require Import List.

From Stdlib Require Import PeanoNat.

From Stdlib Require Import Lia.

Import ListNotations.


(* Extracted target lemma. *)
Lemma searchtree_find_update_neq :
  forall V (d v : V) k1 k2 (m : partial_map V),
    k1 <> k2 ->
    SearchTree.find d k2 (update m k1 v) = SearchTree.find d k2 m.
Proof.
  intros V d v k1 k2 m Hneq.
  unfold SearchTree.find, update, t_update.
  destruct (k1 =? k2) eqn:Heq.
  - apply Nat.eqb_eq in Heq.
    exfalso; apply Hneq; exact Heq.
  - simpl. reflexivity.
Qed.

End CoqLoad_ca1d3569025e.
