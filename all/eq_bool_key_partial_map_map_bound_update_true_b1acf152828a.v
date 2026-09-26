(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_map_bound_update_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b1acf152828a.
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
Lemma searchtree_map_bound_update_eq :
  forall V k v (m : partial_map V),
    map_bound k (update m k v) = true.
Proof.
  intros V k v m.
  unfold map_bound, update, t_update.
  rewrite Nat.eqb_refl.
  simpl.
  reflexivity.
Qed.

End CoqLoad_b1acf152828a.
