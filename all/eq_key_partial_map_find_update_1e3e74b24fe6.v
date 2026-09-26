(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_find_update_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1e3e74b24fe6.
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
Lemma searchtree_find_update_eq :
  forall V (d v : V) k (m : partial_map V),
    SearchTree.find d k (update m k v) = v.
Proof.
  intros V d v k m.
  unfold SearchTree.find, update, t_update.
  rewrite Nat.eqb_refl.
  reflexivity.
Qed.

End CoqLoad_1e3e74b24fe6.
