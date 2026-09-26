(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_find_union_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_15929dcf4609.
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
Lemma searchtree_find_union_left :
  forall V (d : V) k (m1 m2 : partial_map V),
    m2 k = None ->
    SearchTree.find d k (union m1 m2) = SearchTree.find d k m1.
Proof.
  intros V d k m1 m2 Hnone.
  unfold SearchTree.find, union.
  rewrite Hnone.
  destruct (m1 k); reflexivity.
Qed.

End CoqLoad_15929dcf4609.
