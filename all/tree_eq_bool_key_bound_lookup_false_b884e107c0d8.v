(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_bound_false_lookup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b884e107c0d8.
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
Lemma searchtree_bound_false_lookup :
  forall V (d : V) k (t : tree V),
    bound k t = false ->
    lookup d k t = d.
Proof.
  intros V d k t.
  induction t as [| l IHl x vx r IHr]; intros Hb; simpl in *.
  - reflexivity.
  - destruct (k <? x) eqn:Hlt.
    + apply IHl. exact Hb.
    + destruct (k >? x) eqn:Hgt.
      * apply IHr. exact Hb.
      * discriminate.
Qed.

End CoqLoad_b884e107c0d8.
