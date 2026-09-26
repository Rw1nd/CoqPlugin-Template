(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_lookup_insert_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2209565a6c34.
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


(* Extracted target lemma. *)
Lemma searchtree_lookup_insert_neq :
  forall V (d v : V) k1 k2 (t : tree V),
    k1 <> k2 ->
    lookup d k2 (insert k1 v t) = lookup d k2 t.
Proof.
  intros V d v k1 k2 t Hneq.
  revert k1 k2 Hneq.
  induction t as [| l IHl x vx r IHr]; intros k1 k2 Hneq; simpl.
  - destruct (k2 <? k1) eqn:Hlt.
    + reflexivity.
    + destruct (k2 >? k1) eqn:Hgt.
      * reflexivity.
      * exfalso.
        apply Hneq.
        symmetry.
        apply searchtree_key_compare_eq; assumption.
  - destruct (k1 <? x) eqn:H1.
    + simpl.
      destruct (k2 <? x) eqn:H2.
      * apply IHl. exact Hneq.
      * destruct (k2 >? x) eqn:H3.
        -- reflexivity.
        -- reflexivity.
    + destruct (k1 >? x) eqn:H1'.
      * simpl.
        destruct (k2 <? x) eqn:H2.
        -- reflexivity.
        -- destruct (k2 >? x) eqn:H3.
           ++ apply IHr. exact Hneq.
           ++ reflexivity.
      * assert (k1 = x) as ->.
        { apply searchtree_key_compare_eq; assumption. }
        simpl.
        destruct (k2 <? x) eqn:H2.
        -- reflexivity.
        -- destruct (k2 >? x) eqn:H3.
           ++ reflexivity.
           ++ exfalso.
              apply Hneq.
              apply searchtree_key_compare_eq; assumption.
Qed.

End CoqLoad_2209565a6c34.
