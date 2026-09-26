(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_elements_empty_tree
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_635df7a96ea2.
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
Lemma searchtree_elements_empty_tree :
  forall V,
    elements (@empty_tree V) = [].
Proof.
  reflexivity.
Qed.

End CoqLoad_635df7a96ea2.
