(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_elements_unique_value
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bcb364e42a73.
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

Theorem searchtree_elements_correct : elements_correct_spec.
Admitted.


(* Extracted target lemma. *)
Lemma searchtree_elements_unique_value :
  forall V (d : V) (t : tree V) k v1 v2,
    BST t ->
    In (k, v1) (elements t) ->
    In (k, v2) (elements t) ->
    v1 = v2.
Proof.
  intros V d t k v1 v2 HBST Hin1 Hin2.
  pose proof
    (searchtree_elements_correct V k v1 d t HBST Hin1)
    as [_ Hlook1].
  pose proof
    (searchtree_elements_correct V k v2 d t HBST Hin2)
    as [_ Hlook2].
  rewrite Hlook1 in Hlook2.
  exact Hlook2.
Qed.

End CoqLoad_bcb364e42a73.
