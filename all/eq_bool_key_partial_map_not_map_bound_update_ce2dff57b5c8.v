(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_map_bound_update_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce2dff57b5c8.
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
Lemma searchtree_map_bound_update_neq :
  forall V k1 k2 v (m : partial_map V),
    k1 <> k2 ->
    map_bound k2 (update m k1 v) = map_bound k2 m.
Proof.
  intros V k1 k2 v m Hneq.
  unfold map_bound, update, t_update.
  destruct (k1 =? k2) eqn:Heq.
  - apply Nat.eqb_eq in Heq. contradiction.
  - simpl. reflexivity.
Qed.

End CoqLoad_ce2dff57b5c8.
