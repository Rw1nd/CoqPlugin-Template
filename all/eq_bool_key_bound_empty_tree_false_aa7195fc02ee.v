(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_bound_empty_tree
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aa7195fc02ee.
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
Lemma searchtree_bound_empty_tree :
  forall V k,
    bound k (@empty_tree V) = false.
Proof.
  reflexivity.
Qed.

End CoqLoad_aa7195fc02ee.
