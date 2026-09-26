(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_bound_insert_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_56629dda26c6.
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
Lemma searchtree_bound_insert_eq :
  forall V k v (t : tree V),
    bound k (insert k v t) = true.
Proof.
  intros V k v t.
  induction t as [| l IHl x vx r IHr]; simpl.
  - rewrite Nat.ltb_irrefl.
    unfold gtb.
    rewrite Nat.ltb_irrefl.
    reflexivity.
  - destruct (k <? x) eqn:Hlt.
    + simpl. rewrite Hlt. exact IHl.
    + destruct (k >? x) eqn:Hgt.
      * simpl. rewrite Hlt, Hgt. exact IHr.
      * simpl.
        rewrite Nat.ltb_irrefl.
        unfold gtb.
        rewrite Nat.ltb_irrefl.
        reflexivity.
Qed.

End CoqLoad_56629dda26c6.
