(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_key_compare_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c119a1dbb62.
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
Lemma searchtree_key_compare_eq :
  forall k x,
    k <? x = false ->
    k >? x = false ->
    k = x.
Proof.
  intros k x Hlt Hgt.
  apply Nat.ltb_ge in Hlt.
  unfold gtb in Hgt.
  apply Nat.ltb_ge in Hgt.
  lia.
Qed.

End CoqLoad_3c119a1dbb62.
