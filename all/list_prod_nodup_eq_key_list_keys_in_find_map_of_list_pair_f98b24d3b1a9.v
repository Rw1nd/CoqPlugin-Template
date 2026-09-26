(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_find_map_of_list_in
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f98b24d3b1a9.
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

Lemma searchtree_in_list_keys :
  forall V (lst : list (key * V)) k v,
    In (k, v) lst ->
    In k (list_keys lst).
Proof.
  intros V lst.
  induction lst as [| [k' v'] lst IH]; intros k v Hin; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + inversion Heq; subst. simpl. left. reflexivity.
    + simpl. right. apply (IH k v). exact Hin.
Qed.

Lemma searchtree_find_update_eq :
  forall V (d v : V) k (m : partial_map V),
    SearchTree.find d k (update m k v) = v.
Proof.
  intros V d v k m.
  unfold SearchTree.find, update, t_update.
  rewrite Nat.eqb_refl.
  reflexivity.
Qed.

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
Lemma searchtree_find_map_of_list_in :
  forall V (d v : V) k el,
    NoDup (list_keys el) ->
    In (k, v) el ->
    SearchTree.find d k (map_of_list el) = v.
Proof.
  intros V d v k el Hnd.
  induction el as [| [k' v'] el IH]; intros Hin; simpl in *.
  - contradiction.
  - inversion Hnd as [| a l Hnotin Hnd']; subst a l.
    simpl in Hin.
    destruct Hin as [Heq | Hin].
    + inversion Heq; subst.
      apply searchtree_find_update_eq.
    + assert (k <> k') as Hneq.
      { intro Heq.
        subst k'.
        apply Hnotin.
        apply searchtree_in_list_keys with (v := v).
        exact Hin. }
      rewrite searchtree_find_update_neq by (symmetry; exact Hneq).
      apply IH; [exact Hnd' | exact Hin].
Qed.

End CoqLoad_f98b24d3b1a9.
