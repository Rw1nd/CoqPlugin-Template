(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_lookup_empty_tree
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3f6682320baf.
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
Lemma searchtree_lookup_empty_tree :
  forall V (d : V) k,
    lookup d k empty_tree = d.
Proof.
  reflexivity.
Qed.

End CoqLoad_3f6682320baf.
