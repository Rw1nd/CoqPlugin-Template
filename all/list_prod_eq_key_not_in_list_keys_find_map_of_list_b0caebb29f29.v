(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_find_map_of_list_notin
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b0caebb29f29.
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

Lemma searchtree_find_update_neq :
  forall V (d v : V) k1 k2 (m : partial_map V),
    k1 <> k2 ->
    SearchTree.find d k2 (update m k1 v) = SearchTree.find d k2 m.
Proof.
  intros V d v k1 k2 m Hneq.
  unfold SearchTree.find, update, t_update.
  destruct (k1 =? k2) eqn:Heq.
  - apply Nat.eqb_eq in Heq.
    exfalso; apply Hneq; exact Heq.
  - simpl. reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma searchtree_find_map_of_list_notin :
  forall V (d : V) k el,
    ~ In k (list_keys el) ->
    SearchTree.find d k (map_of_list el) = d.
Proof.
  intros V d k el Hnotin.
  induction el as [| [k' v'] el IH]; simpl in *.
  - reflexivity.
  - assert (k <> k') as Hneq.
    { intro Heq. apply Hnotin. subst. simpl. left. reflexivity. }
    assert (~ In k (list_keys el)) as Hnotin'.
    { intro Hin. apply Hnotin. simpl. right. exact Hin. }
    rewrite searchtree_find_update_neq by (symmetry; exact Hneq).
    apply IH. exact Hnotin'.
Qed.

End CoqLoad_b0caebb29f29.
